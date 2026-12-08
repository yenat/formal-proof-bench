"""Compile the library once: MegLib.lean and Bridge.lean -> .olean files.

    python -m fpbench.build [--out DIR]

Needs Lean 4 v4.34.0 (`lean` on PATH, or FPBENCH_LEAN).  The default output
folder is ~/.cache/formal-proof-bench/lean, where the checker looks unless
FPBENCH_LEAN_LIB names another.
"""
import argparse
import os
import shutil
import subprocess
import sys
import time

from . import lean_check, library


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default=os.path.join(os.path.expanduser("~"), ".cache", "formal-proof-bench", "lean"))
    a = ap.parse_args()
    os.makedirs(a.out, exist_ok=True)
    lean = lean_check.lean_bin()
    env = {**os.environ, "LEAN_PATH": a.out}
    for mod, src in (("MegLib", library.MEGLIB), ("Bridge", library.BRIDGE)):
        shutil.copy(src, os.path.join(a.out, f"{mod}.lean"))
        t0 = time.monotonic()
        r = subprocess.run([lean, "-o", f"{mod}.olean", f"{mod}.lean"],
                           cwd=a.out, env=env, capture_output=True, text=True)
        if r.returncode:
            sys.exit(f"{mod}.lean failed to compile:\n{(r.stdout + r.stderr)[-2000:]}")
        print(f"{mod}.olean built in {time.monotonic() - t0:.0f} s")
    print(f"library ready in {a.out}")


if __name__ == "__main__":
    main()
