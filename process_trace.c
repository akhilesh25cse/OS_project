/*
 * process_trace.c  --  An instrumented demo of the UNIX process API:
 *                      fork(), exec(), wait(), exit().
 *
 * What it does (the "script" of this program):
 *
 *   Phase 1  fork + exec + wait
 *     1. Parent calls fork()             -> child #1 is created.
 *     2. Child #1 calls execvp("sleep", "1") -> same PID, new program image.
 *        "sleep 1" keeps the child alive for about one second.
 *     3. Before calling wait(), the parent CHECKS (waitid with WNOHANG|WNOWAIT)
 *        whether the child is still running, and logs the answer.  If it is,
 *        wait() genuinely BLOCKS until the child terminates; the parent
 *        measures and logs how long it was blocked.  If the child had already
 *        finished, the log says so (event WAIT_CALL_NOBLOCK) and nothing is
 *        shown as blocked.
 *
 *   Phase 2  zombie
 *     4. Parent calls fork()             -> child #2 is created.
 *     5. Child #2 calls exit(0)          -> it terminates immediately.
 *     6. Parent calls waitid(..., WEXITED | WNOWAIT): waits for the child to
 *        terminate WITHOUT reaping it.  When this returns, the child is
 *        GUARANTEED to be a zombie (no scheduler luck involved).
 *     7. Parent reads /proc/<pid>/stat and sees state 'Z' (zombie).
 *     8. Parent pauses on purpose (an ARTIFICIAL delay, logged as "demo") so
 *        you can run   ps -o pid,ppid,stat,cmd -p <pid>   yourself.
 *     9. Parent calls waitpid()          -> the zombie is reaped and vanishes.
 *
 * Logging: every event is ONE JSON line appended to trace.log with a single
 * write() call.  The log file is opened once with O_APPEND before any fork,
 * so parent and children share the same open file; the kernel moves the file
 * offset to the end atomically for every write(), so lines never interleave.
 * (Plain stdio/printf is NOT used for the log: it is buffered, and buffers get
 * duplicated by fork().)
 *
 * Each line has: pid, ppid, timestamp_ms, event, detail   (required fields)
 * plus:          kind   = "syscall" | "observe" | "sync" | "demo"
 *                target = a related PID (e.g. the new child), or 0
 *                prog   = a program name (exec events), or ""
 *
 *   kind "syscall" : a real system call (call or return) from the process API
 *   kind "observe" : parent *observing* something (e.g. via a pipe or /proc)
 *   kind "sync"    : demo plumbing that makes the log order deterministic
 *   kind "demo"    : an ARTIFICIAL delay; NOT the effect of any system call
 *
 * Deterministic ordering: right after fork(), parent and child are separate
 * processes that could log in either order.  To make the trace reproducible,
 * each child blocks on a "gate" pipe until the parent has logged what it needs
 * to log.  That gate is demo plumbing (kind "sync"), not part of the API.
 *
 * Seeing exec() succeed: once exec succeeds the old program (this one) is
 * gone, so the child cannot log "exec worked".  We use the classic trick of a
 * close-on-exec pipe: if exec succeeds the pipe closes automatically and the
 * parent reads EOF; if exec fails the child writes errno into it first.
 *
 * Build:  gcc -std=gnu11 -Wall -Wextra -O0 -o process_trace process_trace.c
 * Run:    ./process_trace [--log PATH] [--zombie-delay-ms N] [--fail-exec]
 *
 * Linux only (needs fork, waitid, pipe2, /proc).  On Windows use WSL2.
 */

#define _GNU_SOURCE /* pipe2(), O_CLOEXEC, waitid() */

#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

static int g_log_fd = -1; /* shared by parent and children (inherited by fork) */

/* ------------------------------------------------------------------ */
/* Logging helpers                                                     */
/* ------------------------------------------------------------------ */

/* Wall-clock time in milliseconds since the Unix epoch. */
static long long now_ms(void)
{
    struct timespec ts;
    if (clock_gettime(CLOCK_REALTIME, &ts) < 0)
        return 0;
    return (long long)ts.tv_sec * 1000LL + ts.tv_nsec / 1000000L;
}

/* Copy src into dst as the inside of a JSON string (escapes " \ and control
 * characters).  Stops early rather than overflow dst. */
static void json_escape(char *dst, size_t cap, const char *src)
{
    size_t o = 0;
    for (; *src; src++) {
        unsigned char c = (unsigned char)*src;
        char tmp[8];
        size_t n;
        switch (c) {
        case '"':  memcpy(tmp, "\\\"", 2); n = 2; break;
        case '\\': memcpy(tmp, "\\\\", 2); n = 2; break;
        case '\n': memcpy(tmp, "\\n", 2);  n = 2; break;
        case '\t': memcpy(tmp, "\\t", 2);  n = 2; break;
        default:
            if (c < 0x20) {
                n = (size_t)snprintf(tmp, sizeof tmp, "\\u%04x", c);
            } else {
                tmp[0] = (char)c;
                n = 1;
            }
        }
        if (o + n + 1 > cap)
            break;
        memcpy(dst + o, tmp, n);
        o += n;
    }
    dst[o] = '\0';
}

static void log_event(const char *kind, const char *event, pid_t target,
                      const char *prog, const char *fmt, ...)
    __attribute__((format(printf, 5, 6)));

/* Build ONE complete JSON line in memory, then emit it with ONE write().
 * A single write() to an O_APPEND file is appended atomically, which keeps
 * lines from different processes from being mixed together. */
static void log_event(const char *kind, const char *event, pid_t target,
                      const char *prog, const char *fmt, ...)
{
    char detail[384], edetail[512], eprog[160], line[1024];
    va_list ap;
    int n;
    ssize_t rc;

    if (g_log_fd < 0)
        return;

    va_start(ap, fmt);
    vsnprintf(detail, sizeof detail, fmt, ap);
    va_end(ap);

    json_escape(edetail, sizeof edetail, detail);
    json_escape(eprog, sizeof eprog, prog ? prog : "");

    n = snprintf(line, sizeof line,
                 "{\"pid\":%ld,\"ppid\":%ld,\"timestamp_ms\":%lld,"
                 "\"event\":\"%s\",\"kind\":\"%s\",\"target\":%ld,"
                 "\"prog\":\"%s\",\"detail\":\"%s\"}\n",
                 (long)getpid(), (long)getppid(), now_ms(), event, kind,
                 (long)target, eprog, edetail);
    if (n < 0 || (size_t)n >= sizeof line) {
        /* Never write a truncated (invalid) JSON line. */
        fprintf(stderr, "log line too long, dropped: %s\n", event);
        return;
    }

    do {
        rc = write(g_log_fd, line, (size_t)n);
    } while (rc < 0 && errno == EINTR);

    if (rc < 0)
        fprintf(stderr, "log write failed: %s\n", strerror(errno));
    else if (rc != n)
        fprintf(stderr, "log write was short (%zd of %d bytes)\n", rc, n);
}

/* Log an error and terminate.  Uses _exit(): no stdio flushing, safe in a
 * forked child.  (The kernel closes any open descriptors for us.) */
static void fatal(const char *what) __attribute__((noreturn));
static void fatal(const char *what)
{
    int saved = errno;
    log_event("observe", "ERROR", 0, NULL, "%s failed: %s (errno=%d)", what,
              strerror(saved), saved);
    fprintf(stderr, "[pid %d] FATAL: %s: %s\n", (int)getpid(), what,
            strerror(saved));
    _exit(EXIT_FAILURE);
}

/* close() with error checking (a failed close is reported but not fatal). */
static void xclose(int fd, const char *what)
{
    if (close(fd) < 0)
        log_event("observe", "ERROR", 0, NULL, "%s: %s", what, strerror(errno));
}

static void make_pipe(int fds[2], const char *what)
{
    if (pipe2(fds, O_CLOEXEC) < 0) /* close-on-exec: not leaked into exec'd programs */
        fatal(what);
}

/* Human-readable description of a wait() status word. */
static void describe_status(int status, char *buf, size_t cap)
{
    if (WIFEXITED(status))
        snprintf(buf, cap, "exited normally with status %d", WEXITSTATUS(status));
    else if (WIFSIGNALED(status))
        snprintf(buf, cap, "was killed by signal %d (%s)", WTERMSIG(status),
                 strsignal(WTERMSIG(status)));
    else
        snprintf(buf, cap, "changed state (raw status 0x%x)", status);
}

/* Read the one-letter process state from /proc/<pid>/stat.
 * Returns the letter (R, S, Z, ...) or 0 if it could not be read. */
static char read_proc_state(pid_t pid, char *comm, size_t commsz)
{
    char path[64], buf[512];
    int fd;
    ssize_t n;
    char *lp, *rp;
    size_t clen;

    snprintf(path, sizeof path, "/proc/%ld/stat", (long)pid);
    fd = open(path, O_RDONLY | O_CLOEXEC);
    if (fd < 0)
        return 0;
    do {
        n = read(fd, buf, sizeof buf - 1);
    } while (n < 0 && errno == EINTR);
    close(fd);
    if (n <= 0)
        return 0;
    buf[n] = '\0';

    /* Format: "pid (comm) S ppid ..." -- comm may contain spaces/parens,
     * so find the LAST ')'. */
    lp = strchr(buf, '(');
    rp = strrchr(buf, ')');
    if (!lp || !rp || rp < lp || rp[1] != ' ' || rp[2] == '\0')
        return 0;
    clen = (size_t)(rp - lp - 1);
    if (clen >= commsz)
        clen = commsz - 1;
    memcpy(comm, lp + 1, clen);
    comm[clen] = '\0';
    return rp[2];
}

/* ARTIFICIAL delay.  Restarts after signal interruptions. */
static void demo_sleep_ms(long ms)
{
    struct timespec req, rem;
    req.tv_sec = ms / 1000;
    req.tv_nsec = (ms % 1000) * 1000000L;
    while (nanosleep(&req, &rem) < 0) {
        if (errno != EINTR)
            break;
        req = rem;
    }
}

/* ------------------------------------------------------------------ */
/* Gate: makes the log order deterministic (demo plumbing, not API)    */
/* ------------------------------------------------------------------ */

/* Child side: close the write end, then block until the parent closes ITS
 * write end (read() returns 0 = EOF). */
static void child_wait_for_gate(int gate_r, int gate_w)
{
    char b;
    ssize_t r;
    xclose(gate_w, "close(gate write end) in child");
    do {
        r = read(gate_r, &b, 1);
    } while (r < 0 && errno == EINTR);
    if (r < 0)
        fatal("read(gate)");
    xclose(gate_r, "close(gate read end) in child");
}

/* Parent side: log the release, then close the write end. */
static void release_child(int gate_w, pid_t child)
{
    log_event("sync", "SYNC_RELEASE_CHILD", child, NULL,
              "DEMO PLUMBING (not a syscall of interest): parent lets child %d "
              "continue so the log order is reproducible",
              (int)child);
    xclose(gate_w, "close(gate write end) in parent");
}

/* ------------------------------------------------------------------ */
/* Phase 1: fork + exec + wait                                         */
/* ------------------------------------------------------------------ */

static void child_exec_branch(int gate_r, int gate_w, int err_r, int err_w,
                              char *const argv[]) __attribute__((noreturn));
static void child_exec_branch(int gate_r, int gate_w, int err_r, int err_w,
                              char *const argv[])
{
    int saved;
    ssize_t w;

    xclose(err_r, "close(errpipe read end) in child");
    child_wait_for_gate(gate_r, gate_w);

    log_event("syscall", "FORK_RETURN_CHILD", 0, NULL,
              "fork() returned 0 in the child: I am a NEW process, pid %d, a "
              "copy of my parent (ppid %d)",
              (int)getpid(), (int)getppid());

    log_event("syscall", "EXEC_CALL", 0, argv[0],
              "calling execvp(\"%s\", ...): the program running in this process "
              "is about to be replaced. The PID will NOT change.",
              argv[0]);

    execvp(argv[0], argv);

    /* execvp() only returns if it FAILED (returns -1). */
    saved = errno;
    log_event("syscall", "EXEC_FAILED", 0, argv[0],
              "execvp() returned -1: %s (errno=%d). The process image was NOT "
              "replaced; I am still the old program.",
              strerror(saved), saved);
    log_event("syscall", "EXIT_CALL", 0, NULL,
              "calling _exit(127) after the failed exec (_exit skips stdio "
              "flushing, the right choice in a forked child)");

    /* Tell the parent exec failed, then exit. */
    do {
        w = write(err_w, &saved, sizeof saved);
    } while (w < 0 && errno == EINTR);
    _exit(127);
}

static void demo_fork_exec_wait(char *const exec_argv[])
{
    int gate[2], errp[2];
    int child_errno = 0, status = 0, rc, child_still_running;
    ssize_t r;
    pid_t child, w;
    char st[96];
    siginfo_t probe;
    struct timespec t_start, t_end;
    long waited_ms;

    make_pipe(gate, "pipe2(gate)");
    make_pipe(errp, "pipe2(errpipe)");

    log_event("syscall", "FORK_CALL", 0, NULL,
              "parent calls fork() to create child #1 (which will exec \"%s\")",
              exec_argv[0]);

    child = fork();
    if (child < 0)
        fatal("fork");
    if (child == 0)
        child_exec_branch(gate[0], gate[1], errp[0], errp[1], exec_argv);

    /* ---- parent continues here ---- */
    xclose(gate[0], "close(gate read end) in parent");
    xclose(errp[1], "close(errpipe write end) in parent"); /* else we'd never see EOF */

    log_event("syscall", "FORK_RETURN", child, NULL,
              "fork() returned %d in the parent: a new child process now "
              "exists (its ppid is %d)",
              (int)child, (int)getpid());
    release_child(gate[1], child);

    /* Block until exec succeeded (EOF) or failed (we receive errno). */
    do {
        r = read(errp[0], &child_errno, sizeof child_errno);
    } while (r < 0 && errno == EINTR);
    if (r < 0)
        fatal("read(errpipe)");
    xclose(errp[0], "close(errpipe read end) in parent");

    if (r == 0) {
        log_event("observe", "EXEC_CONFIRMED", child, exec_argv[0],
                  "parent observed EOF on the close-on-exec pipe: exec "
                  "SUCCEEDED. PID %d is now running \"%s\" (same PID, new "
                  "program image).",
                  (int)child, exec_argv[0]);
    } else {
        log_event("observe", "EXEC_FAILED_OBSERVED", child, exec_argv[0],
                  "parent read errno=%d (%s) from the pipe: exec FAILED in the "
                  "child.",
                  child_errno, strerror(child_errno));
    }

    /* Now the parent waits for the child.
     *
     * We do NOT assume wait() will block.  First we ask, without blocking and
     * without reaping: "has any state change happened to this child yet?"
     * (waitid with WNOHANG | WNOWAIT).  si_pid stays 0 if the child is still
     * running.  If the child is still alive, the wait() below will block until
     * it terminates.  The check and the wait() are separate calls, so the
     * measured time logged in WAIT_RETURN is the final evidence. */
    memset(&probe, 0, sizeof probe);
    do {
        rc = waitid(P_PID, (id_t)child, &probe, WEXITED | WNOHANG | WNOWAIT);
    } while (rc < 0 && errno == EINTR);
    if (rc < 0)
        fatal("waitid(WNOHANG|WNOWAIT)");
    child_still_running = (probe.si_pid == 0);

    if (child_still_running) {
        log_event("syscall", "WAIT_CALL", child, NULL,
                  "waitid(WNOHANG|WNOWAIT) shows child %d is STILL RUNNING, so "
                  "the parent calls wait() and it BLOCKS (sleeps) until the "
                  "child terminates",
                  (int)child);
    } else {
        log_event("syscall", "WAIT_CALL_NOBLOCK", child, NULL,
                  "waitid(WNOHANG|WNOWAIT) shows child %d has ALREADY "
                  "TERMINATED, so wait() will return immediately WITHOUT "
                  "blocking",
                  (int)child);
    }

    if (clock_gettime(CLOCK_MONOTONIC, &t_start) < 0)
        fatal("clock_gettime");
    do {
        w = wait(&status);
    } while (w < 0 && errno == EINTR);
    if (w < 0)
        fatal("wait");
    if (clock_gettime(CLOCK_MONOTONIC, &t_end) < 0)
        fatal("clock_gettime");
    waited_ms = (long)((t_end.tv_sec - t_start.tv_sec) * 1000L +
                       (t_end.tv_nsec - t_start.tv_nsec) / 1000000L);

    describe_status(status, st, sizeof st);
    if (child_still_running) {
        log_event("syscall", "WAIT_RETURN", w, NULL,
                  "wait() returned pid %d after the parent was blocked for "
                  "%ld ms: that child %s. The kernel has now REAPED it (its "
                  "process-table entry is freed).",
                  (int)w, waited_ms, st);
    } else {
        log_event("syscall", "WAIT_RETURN", w, NULL,
                  "wait() returned pid %d after %ld ms (it did not block): "
                  "that child %s. The kernel has now REAPED it (its "
                  "process-table entry is freed).",
                  (int)w, waited_ms, st);
    }
}

/* ------------------------------------------------------------------ */
/* Phase 2: zombie                                                     */
/* ------------------------------------------------------------------ */

static void child_zombie_branch(int gate_r, int gate_w) __attribute__((noreturn));
static void child_zombie_branch(int gate_r, int gate_w)
{
    child_wait_for_gate(gate_r, gate_w);

    log_event("syscall", "FORK_RETURN_CHILD", 0, NULL,
              "fork() returned 0 in the child: I am a NEW process, pid %d "
              "(ppid %d)",
              (int)getpid(), (int)getppid());
    log_event("syscall", "EXIT_CALL", 0, NULL,
              "calling exit(0): this process terminates and releases its "
              "memory, but the kernel KEEPS a small process-table entry (a "
              "ZOMBIE) until the parent calls wait()");
    exit(0); /* stdout is unbuffered (see main), so exit() is safe here */
}

static void demo_zombie(long delay_ms)
{
    int gate[2];
    pid_t child, w;
    siginfo_t info;
    int status = 0, rc;
    char comm[64] = "?", state, st[96], gone;

    make_pipe(gate, "pipe2(gate)");

    log_event("syscall", "FORK_CALL", 0, NULL,
              "parent calls fork() to create child #2 (the zombie demo; it "
              "will exit immediately)");
    child = fork();
    if (child < 0)
        fatal("fork");
    if (child == 0) {
        child_zombie_branch(gate[0], gate[1]);
    }

    xclose(gate[0], "close(gate read end) in parent");
    log_event("syscall", "FORK_RETURN", child, NULL,
              "fork() returned %d in the parent: child #2 exists", (int)child);

    /* Log the waitid() call BEFORE releasing the child, so the order in the
     * log is deterministic. */
    log_event("syscall", "WAITID_CALL", child, NULL,
              "parent calls waitid(P_PID, %d, ..., WEXITED|WNOWAIT): block "
              "until the child terminates, but do NOT reap it (WNOWAIT)",
              (int)child);
    release_child(gate[1], child);

    memset(&info, 0, sizeof info);
    do {
        rc = waitid(P_PID, (id_t)child, &info, WEXITED | WNOWAIT);
    } while (rc < 0 && errno == EINTR);
    if (rc < 0)
        fatal("waitid");

    log_event("syscall", "WAITID_RETURN", child, NULL,
              "waitid() returned: child %d has TERMINATED (si_code=%s, "
              "si_status=%d) but was NOT reaped, so it is a ZOMBIE right now. "
              "This is guaranteed, not a matter of timing.",
              (int)info.si_pid,
              info.si_code == CLD_EXITED ? "CLD_EXITED" : "other",
              info.si_status);

    state = read_proc_state(child, comm, sizeof comm);
    if (state == 'Z') {
        log_event("observe", "ZOMBIE_CONFIRMED", child, NULL,
                  "/proc/%d/stat reports state 'Z' (zombie, command \"%s\"). "
                  "Try in another terminal: ps -o pid,ppid,stat,cmd -p %d",
                  (int)child, comm, (int)child);
    } else if (state != 0) {
        log_event("observe", "ZOMBIE_CHECK", child, NULL,
                  "/proc/%d/stat reports state '%c' (expected 'Z')",
                  (int)child, state);
    } else {
        log_event("observe", "ZOMBIE_UNVERIFIED", child, NULL,
                  "could not read /proc/%d/stat; relying on the waitid() "
                  "WNOWAIT result as proof of the zombie state",
                  (int)child);
    }

    /* Artificial pause so a human can look at the zombie with ps. */
    log_event("demo", "DEMO_DELAY_START", child, NULL,
              "ARTIFICIAL DELAY of %ld ms (nanosleep). Not a system-call "
              "effect: it only gives you time to run ps and see the zombie.",
              delay_ms);
    demo_sleep_ms(delay_ms);
    log_event("demo", "DEMO_DELAY_END", child, NULL,
              "artificial delay over; the parent now reaps the zombie");

    /* Reap it. */
    log_event("syscall", "REAP_CALL", child, NULL,
              "parent calls waitpid(%d, &status, 0) to REAP the zombie",
              (int)child);
    do {
        w = waitpid(child, &status, 0);
    } while (w < 0 && errno == EINTR);
    if (w < 0)
        fatal("waitpid");

    describe_status(status, st, sizeof st);
    {
        char comm2[64];
        gone = read_proc_state(child, comm2, sizeof comm2) == 0 ? 'y' : 'n';
    }
    log_event("syscall", "REAP_RETURN", w, NULL,
              "waitpid() returned pid %d: the child %s. Its process-table "
              "entry is FREED (/proc entry gone: %s). The zombie no longer "
              "exists.",
              (int)w, st, gone == 'y' ? "yes" : "no");
}

/* ------------------------------------------------------------------ */
/* main                                                                */
/* ------------------------------------------------------------------ */

static void usage(const char *argv0)
{
    fprintf(stderr,
            "usage: %s [--log PATH] [--zombie-delay-ms N] [--fail-exec]\n"
            "  --log PATH            where to write the JSON-lines trace "
            "(default trace.log)\n"
            "  --zombie-delay-ms N   artificial pause while the zombie exists "
            "(default 1500)\n"
            "  --fail-exec           try to exec a command that does not "
            "exist, to show exec failure\n",
            argv0);
}

int main(int argc, char **argv)
{
    const char *log_path = "trace.log";
    long delay_ms = 1500;
    int fail_exec = 0;
    int i;

    /* "sleep 1": the exec'd program stays alive ~1 s, long enough for the
     * parent to genuinely block in wait(). */
    static char *sleep_argv[] = {"sleep", "1", NULL};
    static char *bad_argv[] = {"no_such_command", "1", NULL};

    for (i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--log") == 0 && i + 1 < argc) {
            log_path = argv[++i];
        } else if (strcmp(argv[i], "--zombie-delay-ms") == 0 && i + 1 < argc) {
            char *end;
            errno = 0;
            delay_ms = strtol(argv[++i], &end, 10);
            if (errno != 0 || *end != '\0' || delay_ms < 0 || delay_ms > 60000) {
                fprintf(stderr, "bad --zombie-delay-ms value\n");
                return EXIT_FAILURE;
            }
        } else if (strcmp(argv[i], "--fail-exec") == 0) {
            fail_exec = 1;
        } else {
            usage(argv[0]);
            return 2;
        }
    }

    /* Unbuffered stdout: nothing is left in a stdio buffer that fork() would
     * copy into the child (the classic "output printed twice" bug). */
    setvbuf(stdout, NULL, _IONBF, 0);

    /* Open the log ONCE, before any fork.
     *  O_APPEND  : every write() goes atomically to the end of the file
     *  O_CLOEXEC : the exec'd program (sleep) does not inherit the log fd
     *  O_TRUNC   : start a fresh trace for this run                       */
    g_log_fd = open(log_path, O_WRONLY | O_CREAT | O_TRUNC | O_APPEND | O_CLOEXEC, 0644);
    if (g_log_fd < 0) {
        fprintf(stderr, "cannot open %s: %s\n", log_path, strerror(errno));
        return EXIT_FAILURE;
    }

    log_event("observe", "PROGRAM_START", 0, "process_trace",
              "main() starts: pid %d, ppid %d (the launcher: shell or GUI). "
              "Zombie delay = %ld ms.",
              (int)getpid(), (int)getppid(), delay_ms);

    demo_fork_exec_wait(fail_exec ? bad_argv : sleep_argv); /* phase 1 */
    demo_zombie(delay_ms);                               /* phase 2 */

    log_event("syscall", "EXIT_CALL", 0, NULL,
              "main() returns 0, which calls exit(0): the parent terminates. "
              "Its own parent (shell/GUI) will reap it.");

    if (close(g_log_fd) < 0) {
        fprintf(stderr, "close(log): %s\n", strerror(errno));
        return EXIT_FAILURE;
    }
    return EXIT_SUCCESS;
}
