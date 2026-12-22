# Adaptive dimension shifting in language model training

**kineteq.ai research**  ·  Formal companion to the 21 December 2026 preprint

Two models can have the same parameter count, see the same number of targets and face different minimum attainable losses. This package proves that statement for two explicit conditional distributions. It also gives a separate, reproducible check of the training costs measured on Tiny Shakespeare.

## Start with the example

Open the accompanying article at Section 5, then search the main Lean file for `ten_trillion_separation`. The theorem combines the exact-width result, real-valued logarithm bounds and a lower bound that holds for every choice of the narrow head's hidden states, weights and bias.

Both count tables have 20,000 contexts with 500 million targets each. The parameter count of the dense architecture is independently set to 10 trillion. The two roles of that number are unrelated.

| Source | Width 50,000 | Width 12,500 |
| --- | --- | --- |
| 10,000 groups of two symbols | Can attain about 2.298923489 nats | Can attain the same entropy |
| 20,000 one-symbol groups | Can attain about 2.299988371 nats | Every shared affine softmax head exceeds 2.300024224 nats |

At 2.30 nats the quarter-width model therefore succeeds on one constructed source and fails on the other. The numerical separation is small by design. No ten-trillion-parameter model was trained. The result concerns the probabilities a head can express, leaving the training algorithm and time to convergence open.

## Verify the proofs

Use [Lean and Elan](https://lean-lang.org/install/) with Git and Python 3.10 or later. From this directory run the following commands. The initial setup downloads the pinned toolchain, Mathlib and its dependencies. With an existing matching Mathlib environment, the main file also works on its own.

```sh
lake exe cache get
lake env lean -DwarningAsError=true AdaptiveDimensionShifting.lean
lake env python3 check.py
```

The pinned Lean release is 4.24.0. The Mathlib v4.24.0 source revision is `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. For local verification the same sources and cached compiled dependencies were supplied to Lake from disk. A fresh download requires network access. The archive omits the Lean toolchain and compiled dependencies.

The main file contains 132 public theorems and seven private helper theorems. The two supplemental files contain 52 further declarations, including alternative proofs of some steps. These counts describe the proof code and should not be interpreted as independent research findings. The checker reruns Lean with warnings treated as errors and appends a dependency query for every named theorem to temporary copies. It permits only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The recorded output is in `evidence/lean-check.txt`. The two supplemental proofs can also be checked using only Lean's standard library.

```sh
lean extras/Groups.lean
lean extras/Retention.lean
```

## Where to find the mathematics

All names below are relative to the namespace `Kineteq` in the main file.

| Article | Lean declarations | What is checked |
| --- | --- | --- |
| §3 | `Budget.ratio_bounds`, `Budget.relative_gap`, `Budget.budget_iff` | Strict per-token bounds and the exact integer allowance at a common quality target. Positive denominators are cleared in ratio identities. |
| §4 | `Loss.truncated`, `Loss.identity`, `Loss.row` | The exponential remainder and the KL identity yield a truncated quadratic bound for strictly positive probability rows. |
| §4 | `Geometry.centered_loss`, `Spectrum.projection_tail`, `Diagonal.exists_spectral_basis` | Centering contracts squared error. Projection residuals control the spectral tail. A Gram eigenbasis exists for any finite row family. |
| §4 | `Head.affine_rank`, `Head.spectral_bound`, `Results.uniform_spectral_bound` | Centered log rank is at most width plus one. The target spectrum gives one bound for every affine head of that width. |
| §4.1 | `LayerNorm.exact_width`, `Closure.necessary_limit` | Width at least the group count is necessary and sufficient for exact fit. Necessity persists for sequences approaching entropy. |
| §§4.1–5 | `Individual.single_symbol`, `Individual.narrow_barrier`, `History.history_barrier` | A basis and projection trace give the quantitative corollary. Conditional averaging extends it to finite histories whose target depends only on the last symbol. |
| §5 | `Scale.individual_sum`, `Results.ten_trillion_separation` | Real logarithms are bounded by rational Taylor estimates. The separation is proved for actual softmax outputs. |
| §5 | `Budget.scale_parameters`, `Budget.scale_cutoff` | At context 4,096 the exact 1,000-fold allowance is 153,742,595,155 tokens against a 10-trillion-token reference. |
| §§7–8 | `Switch.shock`, `Switch.Trajectory.beats_fixed` | The signed loss jump separates into a first-order term and nonnegative KL. Extra training gain must cover the net switch penalty. |
| §7 | `Quota.optimal_iff`, `Quota.expected_fraction` | The retirement rule optimizes historical score. Uniform fixed-size subsets retain an expected fraction 1 − m/n. |
| §8 and Appendix A.3 | `Results.sharp_retention`, `Results.local_requirement`, `Results.local_ceiling` | The exact best two-sided energy fraction is attained. A nominal 1,024-fold cost ratio requires at least 125/128 retention for a 1,000-fold first-order gain. |

The preprint uses integration for the exponential remainder. The Lean proof compares second derivatives and applies monotonicity twice. It derives the spectral inequality using Parseval and a finite weight budget. The uniform bound uses any valid nonnegative lower bound on each target row's probabilities. The smallest entry gives the article's choice. For the single-symbol case, shifting the target by log q gives a scaled orthonormal basis. The readout spans at most w directions, plus one for the bias and one for the row shift. The remaining directions give the term V − w − 2 with a floor at zero.

The upper construction specifies the centered embeddings, normalization, gain and tied readout. It assumes hidden states can carry those embeddings. No transformer implementation, optimizer, floating-point kernel or wall-clock speed is verified by these theorems. The auxiliary rational proof in `extras/Groups.lean` works at the logit level. The real proof in the main file includes logarithms, softmax and the normalization denominator.

## Recheck the recorded experiment

These commands use the Python standard library and the included observations. They run without downloads, training or model weights.

```sh
python3 -B crossings.py
python3 -B recheck.py study
```

The first program reads the 66 primary records and recomputes the median of three paired FLOP ratios at the first scheduled crossing. At 2.30 nats per character, the adaptive width-128 policy saved 5.13×, fixed width 128 saved 5.31× and fixed width 64 saved 11.81×. The stricter comparison uses the dense score at the crossing itself. None of the 63 narrow runs reached its paired dense final monitored loss.

The second program uses 81 distinct prefix files and compares 1,350 reconstructed rows with the article's budget table. It checks 1,431 overlapping validation measurements. At a 1,000-fold budget, 0 of 135 settings attained 2.30 under each convention. The best observed losses were 2.76309884 with square attention and 2.72261959 with triangular accounting. Both came from a fixed or still-unswitched prefix. Only 24 of 60 adaptive settings could be scored after an exchange. Settings share data, seeds and prefixes.

The files in `study/` are the subset of the article's replication archive required by these two scripts. The stored results are in `evidence/crossings.txt` and `evidence/benchmark.txt`. The scripts check consistency with stored observations, leaving the original training, dataset and measurement pipeline outside Lean. The full article source archive contains the remaining experiments, plotting scripts and training code.

Before rebuilding, run `sha256sum --check --quiet SHA256SUMS` on systems with GNU coreutils to verify the distributed files.
