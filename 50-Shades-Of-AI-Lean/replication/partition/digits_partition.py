"""Minimum partition counts and constructive bounds on held-out digits.

Run python digits_partition.py using ../dynamic/requirements.txt. Reuses
../dynamic/digits.py and checks the replay against ../dynamic/checkpoints.csv.
The sample size n is 449, m counts grid intervals, B is the output range,
and eta is the allowed change in optimal uniform error across tasks.

binary_exact preserves the whole binary profile to eta. grid_zero_exact
preserves only which grid tasks have error zero. grid_lower and grid_upper
bound the minimum for preserving the whole grid profile to eta. They do
not estimate a minimum cover or an exact chromatic number.
"""
from pathlib import Path
import csv
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'dynamic'))
import digits as d  # sets single-thread limits and defines the original split
import numpy as np
from scipy.cluster.hierarchy import complete, fcluster
from scipy.sparse.csgraph import connected_components
from scipy.spatial.distance import pdist, squareform

B = 1.
ETAS = (.125, .20, .25, .30, .375)
INTERVALS = (2, 4, 8, 16)
CONDITIONS = ('true', 'permuted')


def components(D, threshold, strict):
    """A strict threshold tests exact fit. A closed one tests binary error."""
    return connected_components(D < threshold if strict else D <= threshold,
                                directed=False)


def greedy_cover(D, eta):
    """Choose a sample point covering the most uncovered points in each step."""
    balls = D <= eta
    score = balls.sum(axis=1)
    uncovered = np.ones(len(D), dtype=bool)
    centers = []
    while uncovered.any():
        i = score.argmax()
        centers.append(i)
        new = balls[i] & uncovered
        assert new.any()
        score -= balls[new].sum(axis=0)
        uncovered[new] = False
    # Sending every point to the nearest selected center distorts each
    # distance by at most 2 eta, hence each real task error by at most eta.
    assert D[centers].min(axis=0).max() <= eta
    return len(centers)


def quotient_minima(D, labels):
    """Matrix of minima for pairs of blocks indexed by consecutive integers."""
    order = labels.argsort()
    starts = np.flatnonzero(np.r_[True, np.diff(labels[order]) != 0])
    A = D[np.ix_(order, order)]
    return np.minimum.reduceat(np.minimum.reduceat(A, starts, axis=0),
                               starts, axis=1)


def diameter_witness(D, tree, radius):
    """Complete linkage at radius=2 eta. Verify the block metric distortion."""
    labels = fcluster(tree, radius, criterion='distance') - 1
    minima = quotient_minima(D, labels)
    # D is already capped at B. For distinct cells C,E, use
    # d'(C,E) = min D(C,E) + radius. A middle cell has diameter <= radius,
    # giving the triangle inequality via two minimizing pairs. The excess
    # of D over a block minimum is at most two cell diameters.
    metric = minima + radius
    np.fill_diagonal(metric, 0.)
    approx = metric[labels[:, None], labels[None, :]]
    assert np.abs(approx - D).max() <= radius + 1e-12
    return len(minima)


def separated_clique(compatible):
    """A witnessed clique in the graph of incompatible pairs.

    Repeatedly choose the remaining vertex having the fewest non-conflicts,
    breaking ties by held-out row order. Exclude it and its non-conflicts.
    """
    degree = compatible.sum(axis=1)
    chosen = []
    n = len(compatible)
    remaining = np.ones(n, dtype=bool)
    while remaining.any():
        i = np.where(remaining, degree, n+1).argmin()
        chosen.append(i)
        remove = compatible[i] & remaining
        degree -= compatible[remove].sum(axis=0)
        remaining[remove] = False
    assert np.array_equal(compatible[np.ix_(chosen, chosen)],
                          np.eye(len(chosen), dtype=bool))
    return len(chosen)


def ternary_bounds(D, B, eta):
    """Exact conflict graph for m=2 in the regime B/2 < 2 eta < B.

    At strict error < (B-2 eta)/2, the 0 and B endpoints must have
    different components under D <= 2 eta - B/2. All cross-distances
    between their components must exceed 2 eta. This is sufficient:
    assign the middle level to all other components. Each component
    consists of mutually compatible vertices with identical conflicts.
    """
    assert B/2 < 2*eta < B
    k, labels = components(D, 2*eta - B/2, strict=False)
    if k == 1:
        return 1, 1
    minima = quotient_minima(D, labels)
    lower = separated_clique(minima <= 2*eta)
    # Complete linkage uses pair dissimilarities, with no metric assumption.
    tree = complete(squareform(minima))
    colors = fcluster(tree, 2*eta, criterion='distance')
    assert np.all(minima[colors[:, None] == colors[None, :]] <= 2*eta)
    # A proper coloring gives a valid output metric with off-diagonal
    # value B - 2 eta. Cross-block distortions are bounded by 2 eta.
    return lower, len(np.unique(colors))


def counts(dist, B=B, etas=ETAS, intervals=INTERVALS):
    """dist is the condensed vector of ordinary Euclidean pair distances."""
    assert B > 0 and dist.min() > 0
    raw = squareform(dist)
    D = np.minimum(raw, B)
    n = len(D)
    tree = complete(np.minimum(dist, B))
    zero = {m: components(raw, B/m, strict=True)[0] for m in intervals}
    for eta in etas:
        assert eta >= 0
        # Thresholding capped distances also gives one cell at 2 eta >= B.
        k, labels = components(D, 2*eta, strict=False)
        cover = greedy_cover(D, eta)
        cells = diameter_witness(D, tree, 2*eta)
        same = labels[:, None] == labels[None, :]
        diameter_clique = separated_clique(D <= 2*eta)
        for m in intervals:
            delta = B/m
            bound = delta * (n-2)/(n-1) + 2*eta
            packing = separated_clique(D <= bound)
            # Force the two endpoints to 0 and B, and round distances
            # from the zero endpoint upwards on all other points. When
            # 2 eta <= B - delta, every distance > 2 eta forbids merging.
            # For a coarser tolerance use the exact ternary graph when
            # possible, otherwise finite resolution and binary conflicts.
            graph_cells = cells
            if 2*eta >= B:
                combined = graph_cells = 1
            elif 2*eta <= B - delta:
                combined = diameter_clique
            elif m == 2:
                combined, graph_cells = ternary_bounds(D, B, eta)
            else:
                combined = separated_clique((D <= bound) & same)
            lower = max(k, packing, combined)
            upper = min(cover, cells, graph_cells)
            assert 1 <= k <= lower <= upper <= n
            yield dict(n=n, B=B, eta=eta, m=m, delta=delta, binary_exact=k,
                       grid_zero_exact=zero[m], distance_clique=packing,
                       combined_clique=combined, grid_lower=lower,
                       internal_cover=cover, diameter_cells=cells,
                       graph_cells=graph_cells, grid_upper=upper)


def replay():
    with (d.ROOT/'checkpoints.csv').open(newline='') as f:
        reference = {(int(r['seed']), r['condition'], int(r['epoch'])): r
                     for r in csv.DictReader(f)}
    for seed in d.SEEDS:
        for cond in CONDITIONS:
            for epoch, H, training in d.snapshots(seed, cond == 'permuted'):
                H = H - H[d.pr].mean(axis=0)
                H /= np.sqrt((H[d.pr]**2).sum(axis=1).mean())
                dist = pdist(H[d.te])
                ref = reference[seed, cond, epoch]
                assert abs(training - float(ref['training_accuracy'])) < 1e-12
                assert abs(dist[d.cross].min() - float(ref['min_cross_distance'])) < 1e-10
                for record in counts(dist):
                    yield dict(seed=seed, condition=cond, epoch=epoch, **record)


def summarize(rows):
    keys = ('condition', 'epoch', 'n', 'B', 'eta', 'm', 'delta')
    metrics = list(rows[0])[list(rows[0]).index('binary_exact'):]
    groups = {}
    for r in rows:
        key = tuple(r[k] for k in keys)
        groups.setdefault(key, []).append(r)
    for key, records in groups.items():
        assert sorted(r['seed'] for r in records) == list(d.SEEDS)
        out = dict(zip(keys, key))
        for name in metrics:
            v = [r[name] for r in records]
            out[name] = np.mean(v)
            out[name+'_sd'] = np.std(v, ddof=1)
        yield out


def write(name, rows):
    with (HERE/name).open('w', newline='') as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)


def main():
    # Test ties in both component graphs and at 2 eta = B - delta.
    toy = list(counts(np.array([.5, 1., .5]), etas=(.25, .5), intervals=(2,)))
    assert all(r['binary_exact'] == 1 and r['grid_zero_exact'] == 3 for r in toy)
    assert toy[0]['grid_lower'] == toy[0]['grid_upper'] == 2
    chain = pdist(np.arange(5)[:, None]/4.)
    coarse, = counts(chain, etas=(.375,), intervals=(2,))
    assert coarse['diameter_cells'] == 2 and coarse['grid_upper'] == 1
    with d.threadpool_limits(1):
        rows = list(replay())
    assert len(rows) == len(d.SEEDS)*len(CONDITIONS)*len(d.CHECKS)*len(ETAS)*len(INTERVALS)
    summary = list(summarize(rows))
    write('digits_partition.csv', rows)
    write('digits_partition_summary.csv', summary)
    print('condition epoch eta m binary_exact grid_zero_exact grid_lower grid_upper')
    for r in summary:
        if r['epoch'] in (0,30) and r['eta'] == .25:
            print(*(r[k] for k in ('condition','epoch','eta','m','binary_exact',
                                    'grid_zero_exact','grid_lower','grid_upper')))


if __name__ == '__main__':
    main()
