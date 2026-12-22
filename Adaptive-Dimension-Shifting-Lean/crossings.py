#!/usr/bin/env python3
"""Recalculate primary matched-loss costs for the Tiny Shakespeare observations.

kineteq.ai research
Run with Python 3. Only the stored result.json files are used.
"""
from fractions import Fraction
from statistics import median
from pathlib import Path
from recheck import SEEDS, check, read_run

def first(run, loss):
    return next((row for row in run["curve"] if row["loss"] <= loss), None)

def compare(dense, test, threshold, strict=False):
    ref = first(dense, threshold)
    end = first(test, ref["loss"] if strict else threshold)
    if not end:
        return None
    for entry, run in ((ref, dense), (end, test)):
        check(entry["train_flops"] == entry["step"] * run["flops_step"], "Bad FLOP count")
    return end["step"], Fraction(ref["train_flops"], end["train_flops"])

def main():
    root = Path(__file__).resolve().parent / "study"
    dense = {s:read_run(root,s,512,"dense",0) for s in SEEDS}
    records = {}
    final_hits = 0
    for file in sorted((root/"results").glob("*/result.json")):
        seed, width, policy, interval = file.parent.name.split("_")
        seed, width, interval = map(int, (seed, width, interval))
        test = read_run(root, seed, width, policy, interval)
        ref = dense[seed]
        check(ref["stream"] == test["stream"], "Unmatched data stream")
        if width < 512 and first(test,ref["curve"][-1]["loss"]) is not None:
            final_hits += 1
        key = policy, width, interval
        records.setdefault(key, {})[seed] = (compare(ref,test,2.30), compare(ref,test,2.30,True),
                                            test["full_validation_loss"])
    check(len(records)==22, "Expected 22 primary settings")
    print("Estimated matrix FLOP ratios at first recorded crossing of 2.30 nats per character")
    print("A dash indicates at least one missed crossing. Final is the median full-suffix loss.")
    print("Strict compares to the actual dense score at its first 2.30 crossing.")
    print("method    width interval     steps 42/43/44    ratio   strict   final")
    results = {}
    for key in sorted(records,key=lambda x:(-x[1], x[0], x[2])):
        runs=records[key]
        check(set(runs)==set(SEEDS), "Missing paired seed")
        step_text="/".join(str(runs[s][0][0]) if runs[s][0] else "-" for s in SEEDS)
        def ratio(i):
            if any(r[i] is None for r in runs.values()):
                return "-"
            return f"{float(median(r[i][1] for r in runs.values())):.2f}"
        label,width,interval=key
        results[key]=(step_text,ratio(0),ratio(1))
        print(f"{label:<10} {width:4} {interval:8} {step_text:>18} {ratio(0):>8} {ratio(1):>8} "
              f"{median(r[2] for r in runs.values()):7.4f}")
    check(results['dense',512,0][0]=="250/250/225", "Dense step mismatch")
    check(results['adaptive',128,100]==("675/725/800","5.13","4.25"), "Adaptive mismatch")
    check(results['fixed',128,0][1:]==("5.31","5.15"), "Fixed 128 mismatch")
    check(results['fixed',64,0][1]=="11.81", "Fixed 64 mismatch")
    check(final_hits==0,"Unexpected dense-final match")
    print("Narrow runs matching their paired dense final monitored loss: 0/63")
if __name__ == "__main__":
    main()
