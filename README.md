# Process Tracer and Visualizer

A process tracing project using C and Python.

## Requirements
- Linux / WSL2
- GCC
- Python 3
- Tkinter

## Compilation

```bash
gcc -std=gnu11 -Wall -Wextra -O0 -o process_trace process_trace.c
```

## Generate Trace

```bash
./process_trace --log trace.log
```

## Run Visualizer

```bash
python3 visualizer.py
```

## Features
- Process creation and termination tracing
- JSONL event logging
- Process tree visualization
- Step-by-step event replay

**Note:** The C tracer targets Linux/WSL2. The Tkinter visualizer requires a graphical desktop environment.