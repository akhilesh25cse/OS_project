#!/usr/bin/env python3
"""
visualizer.py -- Tkinter visualizer for the UNIX process API

It compiles and runs process_trace.c, reads the JSON-lines trace.log that the C
program writes, and replays it as an animated process tree (fork / exec / wait /
exit / zombie / reap) next to a synchronized event log.

Only the Python standard library is used (tkinter, json, subprocess, os, ...).

The program is organised in four layers so each can be understood on its own:

  1. PARSING     parse_trace()      trace.log text  ->  list[TraceEvent]
  2. MODEL       ProcessModel       TraceEvents     ->  one process-tree snapshot per event
  3. RENDERING   TreeCanvas         snapshot        ->  animated pictures on a tk.Canvas
  4. APP         App                buttons, playback, log panel, compile & run

IMPORTANT FOR DETERMINISM: the timeline is a pure function of trace.log. The
real timestamps are only *displayed*; animation timing comes from the speed
slider. So the same trace.log always replays identically.
"""

from __future__ import annotations

import copy
import json
import math
import os
import shutil
import subprocess
import sys
import time
import tkinter as tk
from dataclasses import dataclass
from tkinter import filedialog, messagebox, ttk
from typing import Dict, List, Optional, Tuple

# --------------------------------------------------------------------------
# Constants
# --------------------------------------------------------------------------

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
C_SOURCE = "process_trace.c"
BINARY = "process_trace"
LOG_FILE = "trace.log"
LOG_PATH = os.path.join(SCRIPT_DIR, LOG_FILE)

IS_WINDOWS = os.name == "nt"
PROCESS_TIMEOUT_S = 30  # kill compile/run if it takes longer than this

# Process states used by the model.
S_RUNNING = "running"
S_BLOCKED = "blocked"
S_EXEC = "exec"
S_EXITING = "exiting"
S_ZOMBIE = "zombie"
S_REAPED = "reaped"

# state -> (fill colour, text colour, legend name, dashed outline?)
STATE_STYLE = {
    S_RUNNING: ("#43A047", "#FFFFFF", "Running", False),
    S_BLOCKED: ("#FFB300", "#000000", "Blocked in wait()/waitid()", False),
    S_EXEC: ("#8E24AA", "#FFFFFF", "Program replaced by exec() (same PID)", False),
    S_EXITING: ("#E53935", "#FFFFFF", "Terminated: exit() called", False),
    S_ZOMBIE: ("#FB8C00", "#000000", "Zombie: exited, not yet reaped", True),
    S_REAPED: ("#9E9E9E", "#FFFFFF", "Reaped: gone from the process table", False),
}

# How to show each event "kind" from the C program.
KIND_LABEL = {
    "syscall": "SYSCALL",
    "observe": "OBSERVE",
    "sync": "SYNC",
    "demo": "DEMO DELAY",
}
KIND_EXPLAIN = {
    "syscall": "Real system call (its call or its return).",
    "observe": "The parent observing something (pipe / /proc), not a system call to learn.",
    "sync": "Demo plumbing that makes the log order reproducible. NOT part of the process API.",
    "demo": "ARTIFICIAL delay added for the demo. NOT the effect of any system call.",
}

REQUIRED_FIELDS = ("pid", "ppid", "timestamp_ms", "event", "detail")


# ==========================================================================
# 1. PARSING
# ==========================================================================

class TraceError(Exception):
    """Raised for problems the user should see (missing file, empty trace...)."""


@dataclass
class TraceEvent:
    index: int          # position in the file (0-based, valid events only)
    pid: int            # process that WROTE this log line
    ppid: int
    timestamp_ms: int
    event: str          # e.g. "FORK_RETURN"
    detail: str         # human-readable text from the C program
    kind: str = "syscall"
    target: int = 0     # related PID (e.g. the new child), 0 if none
    prog: str = ""      # program name for exec-related events


def parse_trace(path: str) -> Tuple[List[TraceEvent], List[str]]:
    """Read a JSON-lines trace. Bad lines are skipped and reported as warnings."""
    try:
        with open(path, "r", encoding="utf-8", errors="replace") as fh:
            lines = fh.read().splitlines()
    except FileNotFoundError:
        raise TraceError(f"Trace file not found:\n{path}\n\nRun 'Compile & Run' first.")
    except OSError as exc:
        raise TraceError(f"Cannot read trace file:\n{path}\n\n{exc}")

    events: List[TraceEvent] = []
    warnings: List[str] = []
    for lineno, raw in enumerate(lines, start=1):
        raw = raw.strip()
        if not raw:
            continue
        try:
            obj = json.loads(raw)
        except json.JSONDecodeError as exc:
            warnings.append(f"line {lineno}: invalid JSON ({exc.msg}) - skipped")
            continue
        if not isinstance(obj, dict):
            warnings.append(f"line {lineno}: not a JSON object - skipped")
            continue
        missing = [k for k in REQUIRED_FIELDS if k not in obj]
        if missing:
            warnings.append(f"line {lineno}: missing field(s) {', '.join(missing)} - skipped")
            continue
        try:
            events.append(TraceEvent(
                index=len(events),
                pid=int(obj["pid"]),
                ppid=int(obj["ppid"]),
                timestamp_ms=int(obj["timestamp_ms"]),
                event=str(obj["event"]),
                detail=str(obj["detail"]),
                kind=str(obj.get("kind", "syscall")),
                target=int(obj.get("target", 0) or 0),
                prog=str(obj.get("prog", "") or ""),
            ))
        except (TypeError, ValueError) as exc:
            warnings.append(f"line {lineno}: bad field type ({exc}) - skipped")

    if not events:
        raise TraceError(f"{path}\ncontains no valid trace events.")
    return events, warnings


# ==========================================================================
# 2. PROCESS-STATE MODEL
# ==========================================================================

@dataclass
class Proc:
    """One node of the process tree at one moment in time."""
    pid: int
    ppid: int
    program: str
    state: str = S_RUNNING
    label: str = "RUNNING"   # short text drawn under the node
    flash: str = ""          # "exec" / "fail": triggers a one-off pulse animation


@dataclass
class Step:
    """What to show in the detail panel for one event."""
    event: TraceEvent
    syscall: str
    result: str


@dataclass
class Timeline:
    steps: List[Step]
    snapshots: List[Dict[int, Proc]]   # snapshots[0] = empty; snapshots[i+1] = after event i


class ProcessModel:
    """
    Applies trace events, one at a time, to a dictionary {pid: Proc}.
    Each _on_<event_name> method says what that event means for the tree.
    Unknown events are tolerated (they just don't change any state).
    """

    def __init__(self) -> None:
        self.procs: Dict[int, Proc] = {}

    # ---- helpers ---------------------------------------------------------
    def _proc(self, pid: int, ppid: int) -> Proc:
        """Get a process, creating it if the trace mentions it for the first time."""
        if pid not in self.procs:
            self.procs[pid] = Proc(pid, ppid, "?")
        return self.procs[pid]

    @staticmethod
    def _set(p: Proc, state: str, label: Optional[str] = None) -> None:
        p.state = state
        p.label = label or STATE_STYLE[state][2].upper()

    @staticmethod
    def _describe(p: Proc) -> str:
        return f"PID {p.pid} ({p.program}) is now: {STATE_STYLE[p.state][2]}"

    # ---- main entry point ------------------------------------------------
    def apply(self, ev: TraceEvent) -> Tuple[str, str]:
        """Update the tree for one event. Returns (system call name, resulting state text)."""
        for p in self.procs.values():
            p.flash = ""                       # pulses last for one event only
        self._proc(ev.pid, ev.ppid)
        handler = getattr(self, "_on_" + ev.event.lower(), None)
        if handler is None:
            return (f"(unrecognised event {ev.event})", "No change to the process tree.")
        return handler(ev)

    # ---- event handlers --------------------------------------------------
    def _on_program_start(self, ev):
        p = self.procs[ev.pid]
        p.program = ev.prog or p.program
        self._set(p, S_RUNNING)
        return ("(program start, no system call)",
                f"PID {p.pid} is RUNNING and is the root of the tree. Its PPID {ev.ppid} is "
                f"the launcher (shell or GUI), which is not drawn.")

    def _on_fork_call(self, ev):
        return ("fork() - about to be called",
                f"PID {ev.pid} is still RUNNING; no child exists yet.")

    def _on_fork_return(self, ev):
        parent = self.procs[ev.pid]
        child = Proc(ev.target, ev.pid, parent.program)      # a child starts as a COPY
        self._set(child, S_RUNNING)
        self.procs[ev.target] = child
        return ("fork()",
                f"New child PID {ev.target} (PPID {ev.pid}) now exists, running the same program "
                f"as its parent. Both are RUNNING. fork() returned {ev.target} to the parent "
                f"and 0 to the child.")

    def _on_fork_return_child(self, ev):
        return ("fork() - child's side",
                f"PID {ev.pid} sees fork() return 0, which is how a process knows it is the "
                f"child. State: RUNNING.")

    def _on_exec_call(self, ev):
        return ("execvp() - about to be called",
                f"PID {ev.pid} is still RUNNING the OLD program until exec succeeds.")

    def _on_exec_confirmed(self, ev):
        child = self._proc(ev.target, ev.pid)
        child.program = ev.prog or child.program
        self._set(child, S_EXEC, f"EXEC'D -> {child.program}")
        child.flash = "exec"
        return ("execvp() succeeded",
                f"PID {child.pid} is UNCHANGED but its program is now '{child.program}' "
                f"(memory image replaced; PPID is still {child.ppid}).")

    def _on_exec_failed(self, ev):
        p = self.procs[ev.pid]
        self._set(p, S_RUNNING, "EXEC FAILED (still old program)")
        p.flash = "fail"
        return ("execvp() FAILED (returned -1)",
                f"PID {p.pid} keeps its old program and keeps RUNNING; it must handle the error.")

    def _on_exec_failed_observed(self, ev):
        return ("(parent observes exec failure)",
                f"Parent PID {ev.pid} learned through the pipe that exec failed in child {ev.target}.")

    def _on_wait_call(self, ev):
        # The C program only logs WAIT_CALL when it has verified that the child
        # is still running, i.e. wait() really will block.
        p = self.procs[ev.pid]
        self._set(p, S_BLOCKED, "BLOCKED in wait()")
        return ("wait()",
                f"Parent PID {p.pid} is BLOCKED (sleeping): its child is still running, so "
                f"wait() cannot return until that child terminates.")

    def _on_wait_call_noblock(self, ev):
        # The child had ALREADY terminated when the parent checked, so no blocking.
        p = self.procs[ev.pid]
        self._set(p, S_RUNNING, "RUNNING (wait() will not block)")
        return ("wait() - will NOT block",
                f"Parent PID {p.pid} stays RUNNING: its child had already terminated, so wait() "
                f"returns immediately instead of blocking.")

    def _on_wait_return(self, ev):
        parent = self.procs[ev.pid]
        self._set(parent, S_RUNNING)
        child = self._proc(ev.target, ev.pid)
        self._set(child, S_REAPED, "REAPED (exited, collected)")
        return ("wait() returns",
                f"Parent PID {parent.pid} is RUNNING again. Child {child.pid} had exited; the "
                f"kernel briefly held it as a zombie and wait() has now REAPED it. (The child's "
                f"own exit is not logged by the child: after a successful exec it runs a "
                f"different program, which cannot write to the trace.)")

    def _on_waitid_call(self, ev):
        p = self.procs[ev.pid]
        self._set(p, S_BLOCKED, "BLOCKED in waitid(WNOWAIT)")
        return ("waitid(..., WNOWAIT)",
                f"Parent PID {p.pid} is BLOCKED until child {ev.target} terminates. WNOWAIT "
                f"means: tell me, but do NOT reap it.")

    def _on_waitid_return(self, ev):
        parent = self.procs[ev.pid]
        self._set(parent, S_RUNNING)
        child = self._proc(ev.target, ev.pid)
        self._set(child, S_ZOMBIE, "ZOMBIE <defunct>")
        return ("waitid() returns",
                f"Child {child.pid} has terminated but was NOT reaped: it is a ZOMBIE. Parent "
                f"PID {parent.pid} is RUNNING again.")

    def _on_zombie_confirmed(self, ev):
        child = self._proc(ev.target, ev.pid)
        self._set(child, S_ZOMBIE, "ZOMBIE (/proc says Z)")
        return ("(read /proc/<pid>/stat)",
                f"Linux itself reports PID {child.pid} in state 'Z'. Still a ZOMBIE.")

    def _on_zombie_check(self, ev):
        return ("(read /proc/<pid>/stat)", "Unexpected state letter; see detail. No change.")

    def _on_zombie_unverified(self, ev):
        return ("(read /proc/<pid>/stat)",
                f"/proc unavailable; the waitid() result already proved PID {ev.target} is a zombie.")

    def _on_demo_delay_start(self, ev):
        return ("(ARTIFICIAL delay - not a system call)",
                f"Nothing changes: zombie {ev.target} stays a ZOMBIE while the parent sleeps so you "
                f"can run `ps` yourself.")

    def _on_demo_delay_end(self, ev):
        return ("(ARTIFICIAL delay ends)", "Nothing changes; zombie still exists.")

    def _on_sync_release_child(self, ev):
        return ("(demo synchronisation, not a syscall of interest)",
                f"No state change. Child {ev.target} is allowed to continue so the log order is "
                f"deterministic.")

    def _on_reap_call(self, ev):
        return ("waitpid()",
                f"Parent PID {ev.pid} asks the kernel to collect child {ev.target}. The child is "
                f"already dead, so this does not block. Zombie still visible until it returns.")

    def _on_reap_return(self, ev):
        child = self._proc(ev.target, ev.pid)
        self._set(child, S_REAPED, "REAPED (zombie removed)")
        return ("waitpid() returns",
                f"Zombie {child.pid} is REAPED: its process-table entry is freed and it "
                f"disappears from `ps`.")

    def _on_exit_call(self, ev):
        p = self.procs[ev.pid]
        self._set(p, S_EXITING, "TERMINATED (exit called)")
        if p.ppid in self.procs:
            note = (f"It releases its resources; the kernel keeps a process-table entry so "
                    f"parent {p.ppid} can collect its exit status (zombie until reaped).")
        else:
            note = "It is the root: its own parent (shell/GUI) will collect it."
        return ("exit()", f"PID {p.pid} terminates. {note}")

    def _on_error(self, ev):
        return ("(error reported by the C program)", "See the detail text. No state change.")


def build_timeline(events: List[TraceEvent]) -> Timeline:
    """Replay all events once and store a snapshot after each. Pure and deterministic."""
    model = ProcessModel()
    snapshots: List[Dict[int, Proc]] = [{}]
    steps: List[Step] = []
    for ev in events:
        syscall, result = model.apply(ev)
        snapshots.append(copy.deepcopy(model.procs))
        steps.append(Step(ev, syscall, result))
    return Timeline(steps, snapshots)


# ==========================================================================
# 3. RENDERING
# ==========================================================================

def hex_to_rgb(h: str) -> Tuple[float, float, float]:
    return (int(h[1:3], 16), int(h[3:5], 16), int(h[5:7], 16))


def rgb_to_hex(c) -> str:
    return "#%02x%02x%02x" % tuple(max(0, min(255, int(round(v)))) for v in c)


class VNode:
    """Visual (animated) version of a Proc. Values glide toward their targets."""

    def __init__(self, proc: Proc, x: float, y: float) -> None:
        self.pid = proc.pid
        self.ppid = proc.ppid
        self.x, self.y = x, y            # current drawn position
        self.tx, self.ty = x, y          # where it is heading
        self.scale, self.tscale = 0.0, 1.0
        self.color = hex_to_rgb(STATE_STYLE[proc.state][0])
        self.tcolor = self.color
        self.text_color = STATE_STYLE[proc.state][1]
        self.dashed = False
        self.program = proc.program
        self.label = proc.label
        self.state = proc.state
        self.pulse = 0.0                 # 1 -> 0 ring animation
        self.pulse_color = "#8E24AA"
        self.dying = False


class TreeCanvas:
    """Draws the animated process tree on a tk.Canvas."""

    RADIUS = 36
    FRAME_MS = 33  # ~30 frames per second

    def __init__(self, parent: tk.Widget) -> None:
        self.canvas = tk.Canvas(parent, bg="#FAFAFA", highlightthickness=1,
                                highlightbackground="#BDBDBD")
        self.nodes: Dict[int, VNode] = {}
        self.snapshot: Dict[int, Proc] = {}
        self.focus: set = set()
        self.speed = 1.0
        self._job: Optional[str] = None
        self.canvas.bind("<Configure>", lambda _e: self._retarget())
        self._tick()

    # ---- called by the App ---------------------------------------------
    def set_snapshot(self, snapshot: Dict[int, Proc], focus) -> None:
        """Show a new tree state. New nodes emerge from their parent; missing ones collapse."""
        self.snapshot = snapshot
        self.focus = {f for f in focus if f}
        positions = self._layout(snapshot)

        for pid, proc in snapshot.items():
            vn = self.nodes.get(pid)
            if vn is None:
                parent = self.nodes.get(proc.ppid)
                sx, sy = (parent.x, parent.y) if parent else positions[pid]
                vn = VNode(proc, sx, sy)            # emerges from the parent (fork!)
                self.nodes[pid] = vn
            elif vn.program != proc.program:
                vn.pulse, vn.pulse_color = 1.0, "#8E24AA"   # exec flash
            vn.dying = False
            vn.tscale = 1.0
            vn.ppid = proc.ppid
            vn.program = proc.program
            vn.label = proc.label
            vn.state = proc.state
            fill, text, _name, dashed = STATE_STYLE[proc.state]
            vn.tcolor = hex_to_rgb(fill)
            vn.text_color = text
            vn.dashed = dashed
            vn.tx, vn.ty = positions[pid]
            if proc.flash == "fail":
                vn.pulse, vn.pulse_color = 1.0, "#E53935"
            elif proc.flash == "exec":
                vn.pulse, vn.pulse_color = 1.0, "#8E24AA"

        for pid, vn in self.nodes.items():
            if pid not in snapshot:                  # undone by Step Back / Reset
                vn.dying = True
                vn.tscale = 0.0
                parent = self.nodes.get(vn.ppid)
                if parent:
                    vn.tx, vn.ty = parent.tx, parent.ty

    def destroy(self) -> None:
        if self._job is not None:
            try:
                self.canvas.after_cancel(self._job)
            except tk.TclError:
                pass
            self._job = None

    # ---- layout ---------------------------------------------------------
    def _layout(self, snapshot: Dict[int, Proc]) -> Dict[int, Tuple[float, float]]:
        """Simple tidy-tree layout: leaves spread evenly, parents centred over children."""
        width = max(self.canvas.winfo_width(), 320)
        height = max(self.canvas.winfo_height(), 240)
        children: Dict[int, List[int]] = {}
        roots: List[int] = []
        for pid, proc in snapshot.items():
            if proc.ppid in snapshot and proc.ppid != pid:
                children.setdefault(proc.ppid, []).append(pid)
            else:
                roots.append(pid)

        slots: Dict[int, Tuple[float, int]] = {}
        counter = [0]

        def place(pid: int, depth: int) -> float:
            kids = children.get(pid, [])
            if kids:
                xs = [place(k, depth + 1) for k in kids]
                x = sum(xs) / len(xs)
            else:
                x = float(counter[0])
                counter[0] += 1
            slots[pid] = (x, depth)
            return x

        for r in roots:
            place(r, 0)

        leaves = max(1, counter[0])
        max_depth = max((d for _x, d in slots.values()), default=0)
        top = 80
        gap = min(170.0, (height - top - 90) / max(1, max_depth)) if max_depth else 0
        return {pid: ((x + 0.5) / leaves * width, top + depth * gap)
                for pid, (x, depth) in slots.items()}

    def _retarget(self) -> None:
        """Canvas was resized: keep the same tree, just recompute positions."""
        positions = self._layout(self.snapshot)
        for pid, vn in self.nodes.items():
            if pid in positions and not vn.dying:
                vn.tx, vn.ty = positions[pid]

    # ---- animation loop (driven by Tk's after(), never sleep()) ---------
    def _tick(self) -> None:
        try:
            k = min(0.6, 0.12 * max(0.5, self.speed))   # easing factor per frame
            for pid in list(self.nodes):
                vn = self.nodes[pid]
                vn.x += (vn.tx - vn.x) * k
                vn.y += (vn.ty - vn.y) * k
                vn.scale += (vn.tscale - vn.scale) * k
                vn.color = tuple(c + (t - c) * min(1.0, k * 1.5)
                                 for c, t in zip(vn.color, vn.tcolor))
                vn.pulse = max(0.0, vn.pulse - 0.035 * max(0.5, self.speed))
                if vn.dying and vn.scale < 0.03:
                    del self.nodes[pid]
            self._draw()
            self._job = self.canvas.after(self.FRAME_MS, self._tick)
        except tk.TclError:
            self._job = None  # window was closed

    # ---- drawing --------------------------------------------------------
    def _draw(self) -> None:
        c = self.canvas
        c.delete("all")
        c.create_text(10, 10, anchor="nw", text="Process tree  (arrow = fork(): parent -> child)",
                      font=("Helvetica", 10, "italic"), fill="#546E7A")
        if not self.nodes:
            c.create_text(c.winfo_width() / 2, c.winfo_height() / 2,
                          text="No processes yet.\nPress Play or Step Forward.",
                          font=("Helvetica", 13), fill="#90A4AE", justify="center")
            return

        # arrows first so nodes are drawn on top
        for vn in self.nodes.values():
            parent = self.nodes.get(vn.ppid)
            if parent is None or parent is vn:
                continue
            dx, dy = vn.x - parent.x, vn.y - parent.y
            dist = math.hypot(dx, dy)
            r1, r2 = self.RADIUS * parent.scale, self.RADIUS * vn.scale
            if dist < r1 + r2 + 6:
                continue
            ux, uy = dx / dist, dy / dist
            colour = "#BDBDBD" if vn.state == S_REAPED else "#37474F"
            c.create_line(parent.x + ux * r1, parent.y + uy * r1,
                          vn.x - ux * (r2 + 2), vn.y - uy * (r2 + 2),
                          arrow=tk.LAST, width=2, fill=colour, arrowshape=(12, 14, 5))
            if vn.scale > 0.7:
                mx, my = (parent.x + vn.x) / 2, (parent.y + vn.y) / 2
                c.create_text(mx + 22 * (-uy if uy else 1), my + 4, text="fork()",
                              font=("Helvetica", 9, "italic"), fill=colour)

        for vn in self.nodes.values():
            self._draw_node(vn)

    def _draw_node(self, vn: VNode) -> None:
        c = self.canvas
        r = self.RADIUS * vn.scale
        if r < 1:
            return
        fill = rgb_to_hex(vn.color)

        if vn.pid in self.focus and not vn.dying:          # current event ring
            c.create_oval(vn.x - r - 7, vn.y - r - 7, vn.x + r + 7, vn.y + r + 7,
                          outline="#1E88E5", width=3)
        if vn.pulse > 0:                                   # exec / failure pulse
            pr = r + 8 + 44 * (1 - vn.pulse)
            c.create_oval(vn.x - pr, vn.y - pr, vn.x + pr, vn.y + pr,
                          outline=vn.pulse_color, width=1 + 3 * vn.pulse)

        if vn.dashed:                                      # zombie: dashed outline
            c.create_oval(vn.x - r, vn.y - r, vn.x + r, vn.y + r, fill=fill,
                          outline="#BF360C", width=3, dash=(6, 4))
        else:
            c.create_oval(vn.x - r, vn.y - r, vn.x + r, vn.y + r, fill=fill,
                          outline="#263238", width=2)

        if vn.scale < 0.6:
            return
        if vn.state == S_REAPED:                           # X = gone (drawn under the text)
            d = r * 0.7
            c.create_line(vn.x - d, vn.y - d, vn.x + d, vn.y + d, fill="#616161", width=3)
            c.create_line(vn.x - d, vn.y + d, vn.x + d, vn.y - d, fill="#616161", width=3)
        c.create_text(vn.x, vn.y - 8, text=f"PID {vn.pid}", fill=vn.text_color,
                      font=("Helvetica", 10, "bold"))
        c.create_text(vn.x, vn.y + 9, text=vn.program[:14], fill=vn.text_color,
                      font=("Helvetica", 9))
        c.create_text(vn.x, vn.y - r - 14, text=f"PPID {vn.ppid}", fill="#78909C",
                      font=("Helvetica", 8))
        c.create_text(vn.x, vn.y + r + 14, text=vn.label, fill="#263238",
                      font=("Helvetica", 9, "bold"))


def draw_legend(canvas: tk.Canvas) -> None:
    """Colour legend. Redrawn when the canvas is resized."""
    canvas.delete("all")
    width = max(canvas.winfo_width(), 300)
    col_w = 262
    ncols = max(1, min(3, width // col_w))
    items = list(STATE_STYLE.items())
    rows = math.ceil(len(items) / ncols)
    canvas.config(height=rows * 26 + 52)
    for i, (_state, (fill, _t, name, dashed)) in enumerate(items):
        x = 10 + (i % ncols) * col_w
        y = 12 + (i // ncols) * 26
        if dashed:
            canvas.create_oval(x, y, x + 18, y + 18, fill=fill, outline="#BF360C",
                               width=2, dash=(3, 2))
        else:
            canvas.create_oval(x, y, x + 18, y + 18, fill=fill, outline="#263238", width=1)
        canvas.create_text(x + 26, y + 9, anchor="w", text=name, font=("Helvetica", 9))
    y = 18 + rows * 26
    canvas.create_oval(10, y - 7, 24, y + 7, outline="#1E88E5", width=3)
    canvas.create_text(30, y, anchor="w", font=("Helvetica", 9),
                       text="blue ring = process involved in the current event")
    canvas.create_oval(10, y + 14, 24, y + 28, outline="#8E24AA", width=2)
    canvas.create_text(30, y + 21, anchor="w", font=("Helvetica", 9),
                       text="expanding ring = exec() replaced the program (red = exec failed)")


# ==========================================================================
# 4. APPLICATION (window, playback, compile & run)
# ==========================================================================

def find_compiler() -> Optional[str]:
    """Return a C compiler name, or None. On Windows the compiler lives inside WSL."""
    if IS_WINDOWS:
        return "gcc" if shutil.which("wsl") else None
    for name in ("gcc", "cc", "clang"):
        if shutil.which(name):
            return name
    return None


class App:
    BASE_DWELL_MS = 1500  # time spent on each event at 1x speed

    def __init__(self, root: tk.Tk) -> None:
        self.root = root
        root.title("UNIX Process Visualizer - fork / exec / wait / exit / zombie")
        root.geometry("1320x800")
        root.minsize(1000, 640)

        self.timeline: Optional[Timeline] = None
        self.pos = 0                          # number of events applied so far
        self.playing = False
        self.play_job: Optional[str] = None
        self.busy = False
        self.child: Optional[subprocess.Popen] = None
        self.stage = ""
        self.started_at = 0.0
        self.t0 = 0

        self._build_ui()
        root.protocol("WM_DELETE_WINDOW", self._on_close)
        self.root.after(150, self._autoload)

    # ---- UI construction ---------------------------------------------------
    def _build_ui(self) -> None:
        top = ttk.Frame(self.root, padding=6)
        top.pack(fill="x")
        self.btn_run = ttk.Button(top, text=f"Compile & Run {C_SOURCE}", command=self.compile_and_run)
        self.btn_run.pack(side="left")
        self.btn_load = ttk.Button(top, text="Load trace file...", command=self.load_dialog)
        self.btn_load.pack(side="left", padx=6)
        self.fail_var = tk.BooleanVar(value=False)
        ttk.Checkbutton(top, text="Make exec() fail (demo)", variable=self.fail_var).pack(side="left", padx=10)
        self.status = tk.StringVar(value="Ready.")
        ttk.Label(top, textvariable=self.status, foreground="#455A64").pack(side="left", padx=12)

        bottom = ttk.Frame(self.root, padding=6)
        bottom.pack(side="bottom", fill="x")
        self.btn_reset = ttk.Button(bottom, text="Reset", command=self.reset)
        self.btn_back = ttk.Button(bottom, text="Step Back", command=self.step_back)
        self.btn_play = ttk.Button(bottom, text="Play", command=self.toggle_play)
        self.btn_fwd = ttk.Button(bottom, text="Step Forward", command=self.step_forward)
        for b in (self.btn_reset, self.btn_back, self.btn_play, self.btn_fwd):
            b.pack(side="left", padx=3)
        ttk.Label(bottom, text="   Speed:").pack(side="left")
        self.speed = tk.DoubleVar(value=1.0)
        tk.Scale(bottom, from_=0.25, to=4.0, resolution=0.25, orient="horizontal",
                 length=220, variable=self.speed, command=self._on_speed).pack(side="left")
        ttk.Label(bottom, text="x").pack(side="left")
        self.pos_label = tk.StringVar(value="Event 0 / 0")
        ttk.Label(bottom, textvariable=self.pos_label, font=("Helvetica", 10, "bold")).pack(side="right", padx=8)

        paned = ttk.PanedWindow(self.root, orient="horizontal")
        paned.pack(fill="both", expand=True, padx=6)

        left = ttk.Frame(paned)
        self.tree_view = TreeCanvas(left)
        self.tree_view.canvas.pack(fill="both", expand=True)
        self.legend = tk.Canvas(left, height=90, bg="#FFFFFF", highlightthickness=1,
                                highlightbackground="#BDBDBD")
        self.legend.pack(fill="x", pady=(4, 0))
        self.legend.bind("<Configure>", lambda _e: draw_legend(self.legend))
        paned.add(left, weight=3)

        right = ttk.Frame(paned)
        right.rowconfigure(0, weight=3)
        right.rowconfigure(1, weight=2)
        right.rowconfigure(2, weight=1)
        right.columnconfigure(0, weight=1)

        # --- event log table ---
        log_box = ttk.LabelFrame(right, text="Event log (click a row to jump there)")
        log_box.grid(row=0, column=0, sticky="nsew")
        cols = ("n", "t", "type", "pid", "ppid", "event")
        self.table = ttk.Treeview(log_box, columns=cols, show="headings", height=10, selectmode="browse")
        for col, text, w in (("n", "#", 32), ("t", "t+ms", 56), ("type", "Type", 82),
                             ("pid", "PID", 52), ("ppid", "PPID", 52), ("event", "Event", 170)):
            self.table.heading(col, text=text)
            self.table.column(col, width=w, anchor="w", stretch=(col == "event"))
        sb = ttk.Scrollbar(log_box, orient="vertical", command=self.table.yview)
        self.table.configure(yscrollcommand=sb.set)
        self.table.pack(side="left", fill="both", expand=True)
        sb.pack(side="right", fill="y")
        self.table.tag_configure("demo", background="#FFF8E1", foreground="#795548")
        self.table.tag_configure("sync", foreground="#78909C")
        self.table.tag_configure("observe", foreground="#00695C")
        self.table.bind("<<TreeviewSelect>>", self._on_table_select)

        # --- detail panel ---
        det_box = ttk.LabelFrame(right, text="Current step")
        det_box.grid(row=1, column=0, sticky="nsew", pady=4)
        self.detail = tk.Text(det_box, height=9, wrap="word", font=("Helvetica", 10),
                              bg="#FFFFFF", relief="flat", padx=6, pady=4)
        self.detail.pack(fill="both", expand=True)
        self.detail.tag_configure("label", font=("Helvetica", 10, "bold"), foreground="#1565C0")
        self.detail.tag_configure("warn", foreground="#E65100")
        self.detail.config(state="disabled")

        # --- program output ---
        out_box = ttk.LabelFrame(right, text="Compiler / program output")
        out_box.grid(row=2, column=0, sticky="nsew")
        self.output = tk.Text(out_box, height=5, wrap="word", font=("Courier", 9),
                              bg="#263238", fg="#ECEFF1", relief="flat")
        self.output.pack(fill="both", expand=True)
        self.output.config(state="disabled")
        paned.add(right, weight=2)

        self._render_detail()
        self._update_buttons()

    # ---- small helpers ------------------------------------------------------
    def _out(self, text: str) -> None:
        self.output.config(state="normal")
        self.output.insert("end", text)
        self.output.see("end")
        self.output.config(state="disabled")

    def _clear_output(self) -> None:
        self.output.config(state="normal")
        self.output.delete("1.0", "end")
        self.output.config(state="disabled")

    def _set_busy(self, busy: bool) -> None:
        self.busy = busy
        state = "disabled" if busy else "normal"
        self.btn_run.config(state=state)
        self.btn_load.config(state=state)

    def _on_speed(self, _value=None) -> None:
        self.tree_view.speed = float(self.speed.get())
        if self.playing:                       # apply new dwell time right away
            self._schedule_next()

    # ---- compile & run (non-blocking: Popen + after() polling) ------------
    def compile_and_run(self) -> None:
        if self.busy:
            return
        src = os.path.join(SCRIPT_DIR, C_SOURCE)
        if not os.path.isfile(src):
            messagebox.showerror("Missing file", f"Cannot find {C_SOURCE} next to visualizer.py:\n{src}")
            return
        cc = find_compiler()
        if cc is None:
            msg = ("WSL was not found. The C program uses fork(), which Windows does not have.\n"
                   "Install WSL2 (see the instructions), or use 'Load trace file...' to replay "
                   "a trace.log made on Linux.") if IS_WINDOWS else \
                  "No C compiler found. Install one, e.g.:  sudo apt install gcc"
            messagebox.showerror("No compiler", msg)
            return

        self.pause()
        self._set_busy(True)
        self._clear_output()
        prefix = ["wsl"] if IS_WINDOWS else []     # on Windows run everything inside WSL
        cmd = prefix + [cc, "-std=gnu11", "-Wall", "-Wextra", "-O0", "-o", BINARY, C_SOURCE]
        self.status.set("Compiling...")
        self._out("$ " + " ".join(cmd) + "\n")
        self._launch(cmd, "compile")

    def _launch(self, cmd: List[str], stage: str) -> None:
        try:
            flags = getattr(subprocess, "CREATE_NO_WINDOW", 0)   # no console flash on Windows
            self.child = subprocess.Popen(
                cmd, cwd=SCRIPT_DIR, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                text=True, errors="replace", creationflags=flags)
        except (OSError, ValueError) as exc:
            self._fail(f"Could not start '{cmd[0]}': {exc}")
            return
        self.stage = stage
        self.started_at = time.monotonic()
        self.root.after(50, self._poll)

    def _poll(self) -> None:
        """Called every 50 ms by Tk. Never blocks, so the GUI stays responsive."""
        if self.child is None:
            return
        rc = self.child.poll()
        if rc is None:
            if time.monotonic() - self.started_at > PROCESS_TIMEOUT_S:
                self.child.kill()
                try:
                    self.child.communicate(timeout=5)
                except (subprocess.TimeoutExpired, OSError):
                    pass
                self.child = None
                self._fail(f"The {self.stage} step timed out after {PROCESS_TIMEOUT_S} s.")
                return
            self.root.after(50, self._poll)
            return

        try:
            out = self.child.stdout.read() if self.child.stdout else ""
            if self.child.stdout:
                self.child.stdout.close()
        except OSError:
            out = ""
        self.child = None
        self._out(out or "")

        if self.stage == "compile":
            if rc != 0:
                self._fail(f"Compilation failed (exit code {rc}). See the output panel.")
                return
            self._out("Compiled OK.\n")
            try:
                os.remove(LOG_PATH)               # never show a stale trace after a failed run
            except FileNotFoundError:
                pass
            except OSError as exc:
                self._out(f"(warning: could not delete old trace.log: {exc})\n")
            prefix = ["wsl"] if IS_WINDOWS else []
            cmd = prefix + ["./" + BINARY, "--log", LOG_FILE]
            if self.fail_var.get():
                cmd.append("--fail-exec")
            self.status.set("Running (about 3 s: a 1 s sleep child plus a deliberate zombie pause)...")
            self._out("$ " + " ".join(cmd) + "\n")
            self._launch(cmd, "run")
        else:
            if rc != 0:
                self._fail(f"{BINARY} exited with code {rc}. See the output panel.")
                return
            self._set_busy(False)
            self._load_trace(LOG_PATH, announce=True)

    def _fail(self, message: str) -> None:
        self._set_busy(False)
        self.status.set("Failed.")
        self._out("\n" + message + "\n")
        messagebox.showerror("Error", message)

    # ---- loading a trace -----------------------------------------------------
    def _autoload(self) -> None:
        """If a trace.log from an earlier run exists, load it so replay works immediately."""
        if os.path.isfile(LOG_PATH):
            self._load_trace(LOG_PATH, announce=False, quiet=True)

    def load_dialog(self) -> None:
        path = filedialog.askopenfilename(title="Open a trace file", initialdir=SCRIPT_DIR,
                                          filetypes=[("Trace logs", "*.log *.jsonl *.txt"), ("All files", "*.*")])
        if path:
            self._load_trace(path, announce=True)

    def _load_trace(self, path: str, announce: bool, quiet: bool = False) -> None:
        try:
            events, warnings = parse_trace(path)
        except TraceError as exc:
            self.status.set("Could not load trace.")
            if not quiet:
                messagebox.showerror("Trace error", str(exc))
            return
        self.pause()
        self.timeline = build_timeline(events)
        self.t0 = events[0].timestamp_ms
        self.table.delete(*self.table.get_children())
        for step in self.timeline.steps:
            ev = step.event
            self.table.insert("", "end", iid=str(ev.index), tags=(ev.kind,), values=(
                ev.index + 1, f"+{ev.timestamp_ms - self.t0}", KIND_LABEL.get(ev.kind, ev.kind.upper()),
                ev.pid, ev.ppid, ev.event))
        if warnings:
            self._out("\nTrace warnings:\n  " + "\n  ".join(warnings) + "\n")
        self.status.set(f"Loaded {len(events)} events from {os.path.basename(path)}. "
                        f"Press Play or Step Forward.")
        self._goto(0)
        if announce:
            self.tree_view.speed = float(self.speed.get())

    # ---- playback ------------------------------------------------------------
    def _total(self) -> int:
        return len(self.timeline.steps) if self.timeline else 0

    def _dwell_ms(self) -> int:
        return int(self.BASE_DWELL_MS / max(0.25, float(self.speed.get())))

    def _cancel_job(self) -> None:
        if self.play_job is not None:
            self.root.after_cancel(self.play_job)
            self.play_job = None

    def _schedule_next(self) -> None:
        self._cancel_job()
        if self.playing:
            self.play_job = self.root.after(self._dwell_ms(), self._play_tick)

    def _play_tick(self) -> None:
        self.play_job = None
        if not self.playing:
            return
        if self.pos >= self._total():
            self.pause()
            return
        self._goto(self.pos + 1)
        if self.pos >= self._total():
            self.pause()
        else:
            self._schedule_next()

    def toggle_play(self) -> None:
        if not self.timeline:
            return
        if self.playing:
            self.pause()
            return
        if self.pos >= self._total():
            self._goto(0)
        self.playing = True
        self.btn_play.config(text="Pause")
        self._play_tick()                    # first step immediately, then on a timer

    def pause(self) -> None:
        self.playing = False
        self._cancel_job()
        self.btn_play.config(text="Play")

    def step_forward(self) -> None:
        if self.timeline and self.pos < self._total():
            self.pause()
            self._goto(self.pos + 1)

    def step_back(self) -> None:
        if self.timeline and self.pos > 0:
            self.pause()
            self._goto(self.pos - 1)

    def reset(self) -> None:
        if self.timeline:
            self.pause()
            self._goto(0)

    # ---- showing one position of the timeline ---------------------------------
    def _goto(self, new_pos: int) -> None:
        if not self.timeline:
            return
        self.pos = max(0, min(new_pos, self._total()))
        focus = ()
        if self.pos > 0:
            ev = self.timeline.steps[self.pos - 1].event
            focus = (ev.pid, ev.target)
        self.tree_view.set_snapshot(self.timeline.snapshots[self.pos], focus)

        if self.pos > 0:                      # highlight the current row in the log table
            iid = str(self.pos - 1)
            self.table.selection_set(iid)
            self.table.focus(iid)
            self.table.see(iid)
        else:
            self.table.selection_remove(*self.table.selection())
        self.pos_label.set(f"Event {self.pos} / {self._total()}")
        self._render_detail()
        self._update_buttons()

    def _on_table_select(self, _event=None) -> None:
        """User clicked a row: jump to that event (ignore our own programmatic selection)."""
        sel = self.table.selection()
        if not sel or not self.timeline:
            return
        target = int(sel[0]) + 1
        if target != self.pos:
            self.pause()
            self._goto(target)

    def _update_buttons(self) -> None:
        have = self.timeline is not None
        n = self._total()
        self.btn_play.config(state="normal" if have else "disabled")
        self.btn_reset.config(state="normal" if have and self.pos > 0 else "disabled")
        self.btn_back.config(state="normal" if have and self.pos > 0 else "disabled")
        self.btn_fwd.config(state="normal" if have and self.pos < n else "disabled")

    def _render_detail(self) -> None:
        t = self.detail
        t.config(state="normal")
        t.delete("1.0", "end")

        def row(label: str, text: str, tag: str = "") -> None:
            t.insert("end", label + ": ", "label")
            t.insert("end", text + "\n", tag)

        if not self.timeline:
            t.insert("end", "No trace loaded.\n\nClick 'Compile & Run " + C_SOURCE +
                     "' to build and run the C program, or 'Load trace file...' to replay an "
                     "existing trace.log.")
        elif self.pos == 0:
            t.insert("end", "Start of trace: no processes exist yet.\n\nPress Play, or Step Forward "
                            "to walk through the system calls one at a time.")
        else:
            step = self.timeline.steps[self.pos - 1]
            ev = step.event
            who = f"event written by PID {ev.pid} (PPID {ev.ppid})"
            if ev.target:
                who += f"; other PID involved: {ev.target}"
            warn = "warn" if ev.kind in ("demo", "sync") else ""
            row("System call", step.syscall)
            row("Event type", f"{KIND_LABEL.get(ev.kind, ev.kind)} - {KIND_EXPLAIN.get(ev.kind, '')}", warn)
            row("PID / PPID", who)
            row("What happened", ev.detail)
            row("Resulting state", step.result)
        t.config(state="disabled")

    # ---- shutdown --------------------------------------------------------------
    def _on_close(self) -> None:
        self.pause()
        if self.child is not None:
            try:
                self.child.kill()
            except OSError:
                pass
        self.tree_view.destroy()
        self.root.destroy()


def main() -> None:
    try:
        root = tk.Tk()
    except tk.TclError as exc:
        print(f"Cannot open a window: {exc}\n"
              "On WSL2 you need WSLg (Windows 11 / recent Windows 10) or an X server.",
              file=sys.stderr)
        sys.exit(1)
    App(root)
    root.mainloop()


if __name__ == "__main__":
    main()
