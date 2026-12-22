#!/usr/bin/env python3
"""Replay the 1,000-fold budget calculation from the article's stored observations.

kineteq.ai research

Run with Python 3 and the path to the extracted replication/study directory.
This reads JSON first, computes every result, then compares all fields with
tables/budget.csv. It does not train a model, execute code from the article,
or modify the supplied files. Arithmetic budgets use integer division. Losses
retain the binary64 precision of the original validation and CSV analysis.
"""

import argparse
import csv
import json
import math
from itertools import product
from pathlib import Path

SEEDS = (42, 43, 44)
WIDTHS = (16, 32, 64, 128, 256)
POLICIES = (("fixed", 0), *product(("adaptive", "random"), (1, 10, 100, 1000)))
TARGETS = ("2.30", "3.00", "2.50", "2.00", "dense-final")
COSTS = ("square", "triangular")
STEPS = 1200
SCHEDULE = [0, 1, 5, *range(10, 101, 10), *range(125, STEPS + 1, 25)]
KEY = ("seed", "width", "method", "period", "target", "accounting")


def check(ok, message):
    if not ok:
        raise ValueError(message)


def token_cost(width, convention):
    """Section 3, with 2 blocks, 64 characters of context and a 65-symbol head."""
    attention = 12 * 2 * 64 if convention == "square" else 6 * 2 * (64 + 1)
    return width * (72 * 2 * width + attention + 6 * 65)


def allowance(ref_steps, width, convention):
    # The same 512 predictions per update cancel. Step zero is always included.
    return ref_steps * token_cost(512, convention) // (1000 * token_cost(width, convention))


def read_run(root, seed, width, method, period):
    name = f"{seed}_{width}_{method}_{period}"
    obj = json.loads((root / "results" / name / "result.json").read_text(encoding="utf-8"))
    check(tuple(obj[k] for k in KEY[:4]) == (seed, width, method, period), f"{name}: wrong label")
    check(obj["steps"] == len(obj["train_losses"]) == STEPS, f"{name}: incomplete training")
    check([v["step"] for v in obj["curve"]] == SCHEDULE, f"{name}: wrong schedule")
    check(all(math.isfinite(v["loss"]) for v in obj["curve"]), f"{name}: nonfinite loss")
    for convention, field in zip(COSTS, ("flops_step", "tri_step")):
        check(obj[field] == 512 * token_cost(width, convention), f"{name}: {field} mismatch")
    return obj


def reference(dense, target):
    if target == "dense-final":
        # This comparison uses all 1,200 steps, irrespective of earlier fluctuations.
        return dense["curve"][-1]["loss"], STEPS
    tau = float(target)
    for point in dense["curve"]:
        if point["loss"] <= tau:
            return tau, point["step"]
    raise ValueError(f"Missing dense crossing for seed {dense['seed']} at {target}")


def recompute(root):
    rows, traces, overlaps = [], {}, 0
    for seed in SEEDS:
        dense = read_run(root, seed, 512, "dense", 0)
        refs = {target: reference(dense, target) for target in TARGETS}
        for width in WIDTHS:
            fixed = read_run(root, seed, width, "fixed", 0)
            cap = max(allowance(STEPS, width, kind) for kind in COSTS)
            fixed_name = f"{seed}_{width}_fixed_0"
            for method, period in POLICIES:
                name = f"{seed}_{width}_{method}_{period}"
                # Exchanges follow validation. A switch at cap cannot affect any score.
                trace = fixed_name if not period or period >= cap else name
                if trace not in traces:
                    path = root / "prefix" / f"{trace}.json"
                    traces[trace] = json.loads(path.read_text(encoding="utf-8"))
                rec = traces[trace]
                val, train = rec["val"], rec["train"]
                check(rec["name"] == trace and rec["initial"] == fixed["initial"]
                      and rec["stream"] == fixed["stream"] == dense["stream"],
                      f"{name}: replay provenance mismatch")
                check(len(val) == cap + 1 and len(train) == cap, f"{name}: wrong replay length")
                check(all(map(math.isfinite, val + train)), f"{name}: nonfinite replay")
                shared = min(period or cap, cap)
                check(val[:shared + 1] == traces[fixed_name]["val"][:shared + 1]
                      and train[:shared] == fixed["train_losses"][:shared],
                      f"{name}: pre-exchange observations differ")

                # Full runs cover all fixed settings, period 100 and every width-16 policy.
                primary = method == "fixed" or period == 100 or width == 16
                if primary:
                    full = fixed if not period else read_run(root, seed, width, method, period)
                    check(rec["initial"] == full["initial"] and rec["stream"] == full["stream"]
                          and train == full["train_losses"][:cap], f"{name}: training mismatch")
                    for point in full["curve"]:
                        t = point["step"]
                        if t <= cap:
                            check(val[t] == point["loss"], f"{name}: replay differs at step {t}")
                            overlaps += 1

                for target, (tau, steps) in refs.items():
                    for kind in COSTS:
                        last = allowance(steps, width, kind)
                        # min over ascending indices implements the earliest tie break.
                        best = min(range(last + 1), key=val.__getitem__)
                        rows.append(dict(
                            seed=seed, width=width, method=method, period=period, target=target,
                            tau=tau, accounting=kind, ref_steps=steps, allowance_steps=last,
                            best_val=val[best], best_step=best, gap=val[best] - tau,
                            success=int(val[best] <= tau), phase="full" if primary else "extra",
                            trace=trace, switches_before_best=max(0, best - 1) // period if period else 0,
                        ))
    return rows, len(traces), overlaps


def verify_csv(root, rows):
    def row_key(row):
        return tuple(str(row[k]) for k in KEY)

    pending = {row_key(row): row for row in rows}
    check(len(pending) == len(rows), "Duplicate computed setting")
    with (root / "tables" / "budget.csv").open(encoding="utf-8", newline="") as src:
        reader = csv.DictReader(src)
        check(sorted(reader.fieldnames or []) == sorted(rows[0]), "Unexpected budget.csv columns")
        for line, raw in enumerate(reader, 2):
            key = row_key(raw)
            check(key in pending, f"budget.csv line {line}: unexpected or duplicate setting {key}")
            expected = pending.pop(key)
            check(None not in raw, f"budget.csv line {line}: extra values")
            for field, value in expected.items():
                check(raw[field] is not None and type(value)(raw[field]) == value,
                      f"budget.csv line {line}: {field} recorded {raw[field]}, recomputed {value}")
    check(not pending, f"budget.csv is missing {len(pending)} computed rows")


def report(rows, traces, overlaps):
    print(f"Verified {len(rows)} CSV rows from {traces} replay files. "
          f"{overlaps} scheduled validation overlaps matched exactly.")
    print("Settings may share a prefix. Hits count settings, not independent trials.")
    for target in TARGETS:
        parts = []
        for kind in COSTS:
            group = [r for r in rows if r["target"] == target and r["accounting"] == kind]
            hits = sum(r["success"] for r in group)
            parts.append(f"{kind} {hits}/{len(group)} hits, smallest gap {min(r['gap'] for r in group):+.6f}")
        print(f"{target:>11}  " + "   ".join(parts))
    for kind in COSTS:
        primary = [r for r in rows if r["target"] == "2.30" and r["accounting"] == kind]
        best = min(primary, key=lambda r: r["best_val"])
        adaptive = [r for r in primary if r["method"] == "adaptive"]
        eligible = sum(r["allowance_steps"] > r["period"] for r in adaptive)
        switched = [r["best_val"] for r in adaptive if r["switches_before_best"]]
        post = f"{min(switched):.8f}" if switched else "none"
        print(f"2.30 {kind}: best {best['best_val']:.8f} at step {best['best_step']} "
              f"on {best['trace']}. {eligible}/{len(adaptive)} adaptive settings could "
              f"score after an exchange. Best adaptive minimum following an exchange: {post}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("study", type=Path, help="extracted replication/study directory")
    args = parser.parse_args()
    try:
        rows, traces, overlaps = recompute(args.study)
        verify_csv(args.study, rows)
        report(rows, traces, overlaps)
    except (OSError, ValueError, TypeError, KeyError, IndexError, csv.Error) as exc:
        parser.exit(1, f"Recheck failed: {exc}\n")


if __name__ == "__main__":
    main()
