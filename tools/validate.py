"""Kernel-check generated theorems with the benchmark's own checker and keep
the accepted ones (the oracle proof must be credited under the same rules as
an agent's: earlier declarations only, permitted axioms only).

    python tools/validate.py CANDIDATES.jsonl --out FRESH.jsonl [--limit N]
"""
import argparse
import json
import sys

sys.path.insert(0, __file__.rsplit("/tools/", 1)[0])
from fpbench import lean_check, library  # noqa: E402


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cands")
    ap.add_argument("--out", required=True)
    ap.add_argument("--limit", type=int, default=10**9)
    a = ap.parse_args()
    index = library.index_of()
    rows = [json.loads(l) for l in open(a.cands) if l.strip()][: a.limit]
    done = {}
    try:
        done = {json.loads(l)["name"]: json.loads(l) for l in open(a.out)}
    except FileNotFoundError:
        pass
    kept = rejected = 0
    with open(a.out, "a", encoding="utf-8") as f:
        for r in rows:
            if r["name"] in done:
                continue
            v = lean_check.check(r["statement"], f"exact ({r['proof']})", index[r["after"]] + 1)
            r["kernel"] = v.reason
            f.write(json.dumps(r) + "\n")
            f.flush()
            kept += v.ok
            rejected += not v.ok
            if not v.ok:
                print("rejected", r["name"], v.reason[:150], flush=True)
    print(f"accepted {kept}, rejected {rejected} (new this run)")


if __name__ == "__main__":
    main()
