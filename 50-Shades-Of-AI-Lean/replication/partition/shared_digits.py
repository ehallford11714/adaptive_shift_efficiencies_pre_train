"""Shared cell assignments across hidden representations, with free cell metrics.

Run python shared_digits.py with ../dynamic/requirements.txt. Uses B=1, m=4,
eta=1/4. For a selected set of epochs, a cell is feasible iff its diameter
is <=1/2 in each capped metric. This is exactly a diameter constraint for
the pointwise maximum metric. Each epoch gets its own shifted-minimum cell
metric. A greedy clique and complete linkage bound the minimum cell count.
"""
import csv
from pathlib import Path
import digits_partition as p
import numpy as np
from scipy.spatial.distance import pdist, squareform
from scipy.cluster.hierarchy import complete, fcluster

d = p.d
ROOT = Path(__file__).resolve().parent
SETS = {'final': (30,), 'late': (10, 30), 'endpoints': (0, 30),
        'all': (0, 1, 3, 10, 30)}
T = .5


def shared(matrices, epochs):
    D = np.maximum.reduce([matrices[e] for e in epochs])
    lower = p.separated_clique(D <= T)
    tree = complete(squareform(D))
    upper = p.diameter_witness(D, tree, T)
    labels = fcluster(tree, T, criterion='distance') - 1
    assert 1 <= lower <= upper <= len(D)
    assert np.all(D[labels[:, None] == labels[None, :]] <= T)
    # The same labels are used on every epoch. Check the actual distortion
    # of each separately chosen metric on all original pairs.
    for e in epochs:
        original = matrices[e]
        metric = p.quotient_minima(original, labels) + T
        np.fill_diagonal(metric, 0.)
        assert len(metric) == upper
        assert np.abs(original - metric[labels[:, None], labels[None, :]]).max() <= T+1e-12
    return lower, upper


def run():
    with (ROOT/'digits_partition.csv').open(newline='') as f:
        ref = {(int(r['seed']), r['condition'], int(r['epoch'])): r
               for r in csv.DictReader(f) if r['m']=='4' and r['eta']=='0.25'}
    with (d.ROOT/'checkpoints.csv').open(newline='') as f:
        cross = {(int(r['seed']), r['condition'], int(r['epoch'])):
                 float(r['min_cross_distance']) for r in csv.DictReader(f)}
    for seed in d.SEEDS:
        for cond in p.CONDITIONS:
            matrices = {}
            for epoch, H, _ in d.snapshots(seed, cond == 'permuted'):
                H = H - H[d.pr].mean(axis=0)
                H /= np.sqrt((H[d.pr]**2).sum(axis=1).mean())
                dist = pdist(H[d.te])
                assert abs(dist[d.cross].min()-cross[seed, cond, epoch]) < 1e-10
                matrices[epoch] = squareform(np.minimum(dist, 1.))
            for name, epochs in SETS.items():
                lo, hi = shared(matrices, epochs)
                # Any constituent clique is still a clique in the union.
                single = [ref[seed, cond, e] for e in epochs]
                old = max(int(r['combined_clique']) for r in single)
                if name == 'final':
                    assert (lo, hi) == (old, int(single[0]['diameter_cells']))
                assert old <= hi
                yield dict(seed=seed, condition=cond, group=name,
                           epochs=' '.join(map(str,epochs)), union_clique=lo,
                           max_single_clique=old, lower=max(lo, old), upper=hi)


def main():
    with d.threadpool_limits(1):
        rows = list(run())
    assert len(rows) == 80
    p.write('shared_digits.csv', rows)
    summary = []
    for cond in p.CONDITIONS:
        by = {(r['group'], r['seed']):r for r in rows if r['condition']==cond}
        for name, epochs in SETS.items():
            rec = dict(condition=cond, group=name, epochs=' '.join(map(str,epochs)))
            for key in ('union_clique','max_single_clique','lower','upper'):
                v = [by[name,s][key] for s in d.SEEDS]
                rec[key] = np.mean(v)
                rec[key+'_sd'] = np.std(v, ddof=1)
            summary.append(rec)
            print(cond, name, rec['union_clique'], rec['lower'], rec['upper'])
        for left,right in [('all','final'),('all','late'),('all','endpoints'),
                           ('endpoints','final'),('late','final')]:
            gaps = [by[left,s]['lower'] - by[right,s]['upper'] for s in d.SEEDS]
            print(cond, left, 'minus',right,'min gap',min(gaps),'positive',
                  sum(x>0 for x in gaps))
    p.write('shared_digits_summary.csv', summary)


if __name__ == '__main__':
    main()
