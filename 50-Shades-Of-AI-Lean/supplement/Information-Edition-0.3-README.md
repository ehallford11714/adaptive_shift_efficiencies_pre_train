# Shade Theory · research edition 0.3

The article *Shade Theory – Information content, structure and accessibility* develops the finite-source theory of deterministic readings and restricted prediction. The main source and PDF are in manuscript/. All figures, internal links and bibliography entries are in the single TeX file. Use Tectonic to compile it. The earlier affine-calibration edition and its separate computations are in supplement/.

## Reproduce the proofs

Lean and mathlib are pinned to v4.19.0. With elan installed, run the following commands from the project root. The first run requires network access for dependencies and their cache.

```sh
lake update
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
```

The Lake build of these sources used a locally cached copy of the matching mathlib release. The portable configuration refers to the original tagged git dependency. No build products, cached dependencies or machine-specific manifest are included.

The 65 source modules comprise 24 modules on information and prediction and 41 on calibration and the underlying theory. Shade.lean imports all of them. Audit.lean lists 658 public theorem and lemma declarations in source order, of which 311 are in the new modules. The counts include intermediate lemmas. Private lemmas are checked during compilation. The record in verification.txt was obtained by executing the same audit queries in four batches importing Shade, then concatenating their answers in order. Each recorded declaration uses at most propext, Classical.choice and Quot.sound. No new axioms, proof placeholders or native_decide are used. The full index is in declarations.tsv.

## Read the proofs

Section numbers refer to the article. The opening namespace in the new files is ShadeInfo. In the proofs, p is a reading, q is a task, r is the comparison reading, and K and L are slope bounds. The Lean error function takes a reading, task and slope separately. The article abbreviates it using the scaled distance matrix.

| Topic | Files |
| --- | --- |
| Deterministic refinement, entropy and uniform access | Shading, InfoEntropy, InfoAccess |
| Exact profiles for real and bounded tasks, threshold for transfer | InfoLipschitz, InfoBounded, InfoBridge |
| Binary linkage and finite label grids | InfoBinary, InfoQuantized, InfoGrid |
| Sharp resolution and tolerance | InfoResolution, InfoResolutionExample, InfoNoisy |
| Conditional mean, entropy and radius | InfoRisk, InfoRiskEntropy, InfoSynthesis |
| Posterior prediction and log loss | InfoLogLoss, InfoJoint, InfoComparison |
| Hellman–Raviv and Fano inequalities | InfoClassify, InfoFano |
| Four-state model | InfoFour, InfoFourEntropy, InfoSquareExample, InfoFourProfile |
| Continuous affine risk | InfoCalibration, SharpBasic, SharpResults, SharpQuotient |

For the finite-grid result, read quantized_threshold and quantized_reconstruct first. The proof of finite_resolution bounds a path deficit by counting distinct potential levels. The sharpness example uses Option (Fin (n+1)), hence n+2 states. The statements profile_eq and attains_resolution give equality of the grid profiles and the sharp distance discrepancy at unit grid step. The latter supplies examples for all population sizes at least two and all positive numbers of intervals. The manuscript explains the change of units. The theorem noisy_resolution gives the additive tolerance bound. The extra dimension-free cap by the response range and the matching noisy examples are explained in the article.

The parameterized affine example, analytic enumeration of profile classes, and numerical replications are separate from the theorem audit. The formal four-state examples use the original rational responses. The prose proofs sometimes use a different argument from the corresponding formal proof. For example, the coefficient bound for conditional entropy uses a power series in Lean and an integral in the article. The classification and square-risk bounds concern Bayes error and irreducible error, respectively. They do not bound arbitrary restricted predictors without an approximation term.

## Reproduce the finite tables

The two programs use only Python 3 standard library modules and exact integer arithmetic. They regenerate the included outputs beside the programs. Keep the working directory writable.

```sh
cd replication
python enumerate_profiles.py
python check_resolution.py
```

For profiles.csv read all digit strings as text, retaining leading zeros. Each row is indexed by one reading in lexicographic order from 0000 to 3333. Label states 0,1,2,3. Each metric or single-link string gives the six upper-triangle entries in the pair order (0,1), (0,2), (0,3), (1,2), (1,3), (2,3). The partition field labels blocks by order of first appearance. For the uniform source, entropy is log(4) minus one quarter of the logarithm of entropy_code.

Tasks also appear in lexicographic order. Each digit in a profile represents one task error multiplied by the scale below.

| Column | Task values | Error multiplier | Number of entries |
| --- | --- | --- | --- |
| binary_twice_error | 0, 3 | 2 | 16 |
| ternary_four_times_error | 0, 1.5, 3 | 4 | 81 |
| four_level_twice_error | 0, 1, 2, 3 | 2 | 256 |

The class counts in counts.json are 5 for entropy, 15 for partitions, 47 for binary profiles and 88 for each of the ternary, four-level and distance profiles. The scripts compare partitions of readings, not just the totals.

For resolution.csv, the grid step is one. The states column runs from 2 through 11 and intervals runs from 1 through 6. The exact discrepancy is gap_numerator divided by gap_denominator. All 60 examples check every threshold breakpoint. A zero in tasks_checked means that direct task enumeration was skipped because there were more than 10,000 tasks for that example. All cases together test 1,215 threshold matrices in pairs and 35,402 individual labelings. This is a finite reproduction of the examples.

## Earlier work and integrity

The document supplement/Calibration-Edition-0.2.pdf contains the detailed real, complex, topological and affine-calibration development. Its historical proof register refers to the original 347 public declarations retained here. Its written estimates for the planar and spatial constants go beyond the intervals in SharpResults.lean. Exact optimal values of those two constants are not claimed.

The two older computation scripts in supplement/ have their original outputs beside them. check_quantile.py needs Python 3. The optional symmetric3.py uses SymPy 1.14.0. Neither is needed for the information-theory examples.

SHA256SUMS lists the included files relative to the root of this project. Run `sha256sum -c SHA256SUMS` before editing to verify their contents.
