"""Compare one complete export in fresh, single-threaded checker processes."""

import argparse
import csv
import math
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time


def measure(command):
    start = time.monotonic()
    pid = os.posix_spawnp(command[0], command, os.environ | {"JULIA_NUM_THREADS": "1"})
    _, status, usage = os.wait4(pid, 0)
    code = os.waitstatus_to_exitcode(status)
    if code:
        raise SystemExit(f"{command[0]} returned {code}. No pass or speed ratio recorded.")
    return usage.ru_utime + usage.ru_stime, time.monotonic() - start


def measure_instructions(command, event):
    with tempfile.TemporaryFile(mode="w+t") as stats:
        result = subprocess.run(
            ["perf", "stat", "--no-big-num", "-x", ",", "--log-fd", str(stats.fileno()),
             "-e", event, "--", *command],
            pass_fds=(stats.fileno(),),
            env=os.environ | {"JULIA_NUM_THREADS": "1", "LC_ALL": "C"},
        )
        if result.returncode:
            raise SystemExit(f"{command[0]} or perf exited with {result.returncode}. No score recorded.")
        stats.seek(0)
        counters = [
            (int(row[0]), float(row[4]))
            for row in csv.reader(stats)
            if len(row) >= 5 and row[0].isdigit()
        ]
    if len(counters) != 1 or counters[0][0] <= 0 or not 95 <= counters[0][1] <= 100:
        raise SystemExit(
            "Expected one positive instruction count at 95% coverage or more. "
            "Use --event to select the pinned core's PMU."
        )
    return counters[0][0]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path)
    parser.add_argument("--julia", default="julia")
    parser.add_argument("--nano", default="nl-fast")
    parser.add_argument("--runs", default=3, type=int)
    parser.add_argument("--metric", choices=("cpu", "instructions"), default="cpu")
    parser.add_argument("--cpu", type=int, help="pin the benchmark to this Linux CPU")
    parser.add_argument("--event", default="instructions:u", help="perf event for instruction counts")
    parser.add_argument("--max-ratio", type=float)
    args = parser.parse_args()
    target = args.max_ratio
    strict = target is None and args.metric == "instructions"
    if target is None:
        target = 1.0 if args.metric == "instructions" else 1.2
    if args.runs < 1 or not math.isfinite(target) or target <= 0:
        parser.error("runs and max-ratio must be positive and finite")
    if args.metric == "instructions" and args.cpu is None:
        parser.error("instruction measurements require --cpu")
    if args.cpu is not None:
        if not hasattr(os, "sched_getaffinity") or args.cpu not in os.sched_getaffinity(0):
            parser.error("--cpu must be a Linux CPU available to this process")
        os.sched_setaffinity(0, {args.cpu})
    root = Path(__file__).resolve().parents[1]
    commands = {
        "Lean.jl": [args.julia, "--startup-file=no", "--threads=1", f"--project={root}",
                  str(root / "bin/check.jl"), str(args.export)],
        "nano-lean": [args.nano, str(args.export), "-j", "1", "--no-cache"],
    }
    samples = {k: [] for k in commands}
    for run in range(args.runs):
        for checker in (commands if run % 2 == 0 else reversed(commands)):
            if args.metric == "instructions":
                value = measure_instructions(commands[checker], args.event)
                print(f"{checker} run {run + 1}: {value:,} instructions", flush=True)
            else:
                value, wall = measure(commands[checker])
                print(f"{checker} run {run + 1}: {value:.3f} CPU s, {wall:.3f} wall s", flush=True)
            samples[checker].append(value)
    medians = {name: statistics.median(times) for name, times in samples.items()}
    for name, median in medians.items():
        if args.metric == "instructions":
            print(f"{name} median: {median:,.0f} instructions")
        else:
            print(f"{name} median: {median:.3f} CPU s")
    ratio = medians["Lean.jl"] / medians["nano-lean"]
    relation = "<" if strict else "<="
    print(f"median {args.metric} ratio {ratio:.3f}, target {relation} {target:.3f}")
    if strict:
        return int(medians["Lean.jl"] >= medians["nano-lean"])
    return int(ratio > target)


if __name__ == "__main__":
    sys.exit(main())
