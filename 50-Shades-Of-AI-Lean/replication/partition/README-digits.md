# How many cells do the held-out digit representations need?

Run `python digits_partition.py` in this directory using the versions in
`../dynamic/requirements.txt`. Keep `../dynamic/digits.py` and
`../dynamic/checkpoints.csv` alongside the experiment. The script replays the
original network, including the 900/448/449 split, paired seeds 0 through 9
and permutations seeded by 10000 plus the run seed. At epochs 0, 1, 3, 10
and 30, it centers the 32 hidden features and divides by the RMS radius,
both estimated on the 448 probe images. It computes Euclidean distances on
the same 449 evaluation images throughout. The 100 checkpoints matched
the archived training accuracies within 1e-12 and minimum opposite-parity
distances within 1e-10. No parity labels enter the partition calculation.

The script writes 2,000 observations to `digits_partition.csv` and 200
seed averages with sample standard deviations to
`digits_partition_summary.csv`. The grid spans [0,1], with m = 2, 4, 8 or
16 intervals, spacing Δ = 1/m, and η = 0.125, 0.20, 0.25, 0.30 or 0.375.
An observation counts cells for one seed, training condition, checkpoint,
m and η.

## Results at η = 0.25 and m = 4

| Checkpoint | Binary minimum | Zero-fit minimum | Whole grid lower | Whole grid upper |
|---|---:|---:|---:|---:|
| Shared initialization | 293.7 | 448.2 | 351.2 | 358.0 |
| True labels, epoch 30 | 60.1 | 396.2 | 182.5 | 204.3 |
| Permuted labels, epoch 30 | 335.6 | 448.6 | 375.7 | 379.2 |

These are averages over ten matched runs. At every seed, the true-label
upper bound at epoch 30 was at least 115 cells below the initial lower bound
and at least 159 below the corresponding permuted-label lower bound. At
η = 0.375 and m = 4, the true-label final binary minimum averaged 2.2,
while the mean whole-grid minimum lay between 68.1 and 90.9. A few connected
components can contain long chains whose endpoints a multilevel task can
separate. These comparisons describe these fitted representations on a
fixed set of images. They do not measure classification accuracy or
generalization to new populations.

## Reading the columns

Let D be the Euclidean distance capped at B = 1 and t = 2η. Output distances
between distinct cells may be chosen freely subject to the metric axioms.
The profile records the optimal uniform error for each task.

* `binary_exact` counts components of D ≤ t. This is the exact minimum
  preserving the binary profile to η. At t ≥ B the count is one.
* `grid_zero_exact` counts components of the strict graph D < Δ, the exact
  minimum preserving which grid tasks fit with zero error. It is independent
  of η. It solves a different problem from approximating every task error.
* `distance_clique` greedily selects mutually separated points at distances
  strictly above Δ(n−2)/(n−1) + t, where n = 449.
* `combined_clique` is a greedy clique in the conflict graph. For t ≤ B−Δ,
  including equality, pairs conflict exactly when D > t. For m = 2 and
  B−Δ < t < B, first contract the components of D ≤ t−Δ. Two components
  conflict exactly when their smallest cross-distance exceeds t. This
  follows by asking which pairs can take opposite endpoint labels at
  error strictly below (B−t)/2. Other components can take the middle label.
  These cases cover every parameter combination in the CSV. The script
  also supports a conservative fallback for larger m with t > B−Δ.
  Each clique procedure picks the remaining vertex with the fewest
  compatible neighbors and removes it and its compatible neighbors.
* `internal_cover` counts a greedy cover by radius-η balls centered on
  observed points. Each step chooses a center covering the most remaining
  points. Nearest-center assignment distorts distances by at most t.
* `diameter_cells` uses complete linkage cut at t. For distinct cells
  C and E use the minimum cross-distance plus t. The triangle inequality
  follows because a middle cell has diameter at most t. The script checks
  that every resulting distance changes by at most t.
* `graph_cells` uses the same partition in the diameter regime. In the
  coarse three-level case it cuts complete linkage on the matrix of
  component minima at t. Distinct color classes may then be set at
  distance B−t. The script verifies that each class contains no conflict.
* `grid_lower` takes the largest of the binary and clique bounds.
  `grid_upper` takes the smallest of the three constructive counts.
  The interval bounds the minimum number of cells preserving the whole
  grid profile to η. It describes optimization uncertainty. The bounds
  need not be optimal, and their averages are not confidence intervals.

The script uses double-precision distances and explicit strict or closed
comparisons. A three-point test exercises equality at t = B−Δ. A five-point
chain tests the additional merging allowed in the coarse three-level case.
