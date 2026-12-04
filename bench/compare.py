"""Compare one complete export in fresh, single-threaded checker processes."""

import argparse
import os
from pathlib import Path
import statistics
import sys
import time


def measure(command):
    start = time.monotonic()
    pid = os.posix_spawnp(command[0], command, os.environ | {"JULIA_NUM_THREADS": "1"})
    _, status, usage = os.wait4(pid, 0)
    code = os.waitstatus_to_exitcode(status)
    if code:
        raise SystemExit(f"{command[0]} returned {code}. No pass or speed ratio recorded.")
    return usage.ru_utime + usage.ru_stime, time.monotonic() - start


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path)
    parser.add_argument("--julia", default="julia")
    parser.add_argument("--nano", default="nl-fast")
    parser.add_argument("--runs", default=3, type=int)
    parser.add_argument("--max-ratio", type=float, default=1.2)
    args = parser.parse_args()
    if args.runs < 1 or args.max_ratio <= 0:
        parser.error("runs and max-ratio must be positive")
    root = Path(__file__).resolve().parents[1]
    commands = {
        "Julia": [args.julia, "--startup-file=no", f"--project={root}",
                  str(root / "bin/check.jl"), str(args.export)],
        "nano-lean": [args.nano, str(args.export), "-j", "1"],
    }
    samples = {k: [] for k in commands}
    for run in range(args.runs):
        for checker in (commands if run % 2 == 0 else reversed(commands)):
            cpu, wall = measure(commands[checker])
            print(f"{checker} run {run + 1}: {cpu:.3f} CPU s, {wall:.3f} wall s", flush=True)
            samples[checker].append(cpu)
    medians = {name: statistics.median(times) for name, times in samples.items()}
    for name, median in medians.items():
        print(f"{name} median: {median:.3f} CPU s")
    ratio = medians["Julia"] / medians["nano-lean"]
    print(f"median CPU ratio {ratio:.3f}, target <= {args.max_ratio:.3f}")
    return int(ratio > args.max_ratio)


if __name__ == "__main__":
    sys.exit(main())
