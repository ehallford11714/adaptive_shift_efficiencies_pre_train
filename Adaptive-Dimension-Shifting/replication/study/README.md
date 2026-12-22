# Dimension shifting on Tiny Shakespeare

This package contains a CPU experiment on a two-block, character-level GPT implemented in PyTorch. Begin with Dimension-Shifting-Shakespeare.pdf. The source for the model is train.py, and routing.py implements the moving channel sets. The model follows the small pre-LN nanoGPT design at https://github.com/karpathy/nanoGPT, with a custom runner. This is a controlled scaling study, not a reproduction of that repository's full default training run or an official leaderboard score.

## What was measured

All models learn from scratch with identical training tokens for each seed. Loss is negative log likelihood in natural units per character. A fixed group of 4,096 validation characters supplies the monitored loss and primary threshold 2.30. The entire usable held-out suffix, 111,488 targets, is evaluated at the end of each full run. The monitoring sample is contained in this suffix. The experiment has no separate test set.

The local plan is in plan.md. The 66 primary runs each take 1,200 updates. Across three seeds these include a width-512 reference, five static narrow models, five adaptive and five random models with period 100, plus three other periods for each switching policy at width 16. A secondary prefix-only experiment adds 72 configurations at other widths. Together these cover every requested width, policy, seed and exchange period for the 1,000× question. The secondary configurations do not provide 1,200-step scores. The local design hashes document file identity, not an independently timestamped registration.

The switch happens *after* the checkpoint at each positive multiple of k. At width 16, rounding to one replacement per head means 4 channels are exchanged. At all other narrow widths, 1/8 of the channels change. The full storage bank is not evaluated as a predictor. Channels are indexed within each head, shared through the network, and repeated four times in the feed-forward expansion. Dormant parameters and their moments stay frozen. The Adam bias-correction step counter remains global. The score uses the clipped gradient of the tied embedding and output projection. Each exchange resets the moving average. Running different active models from the same bank is not mathematically equivalent to projecting a dense model's gradient.

## Inspect results without downloading weights

- tables/summary.csv holds median results by setting. Speedups are medians of paired dense-to-candidate cost ratios. They are left blank if any seed misses a target.
- tables/crossings.csv holds per-seed first crossings and the previous scheduled check. A dash or empty field indicates censoring. For the dense-final comparison, use all 1,200 updates of the reference and its own terminal monitored loss.
- tables/budget.csv is the stepwise audit for 1,000×. Choose the target and accounting convention before counting rows. For a given seed and width, the maximum affordable updates are floor(reference steps × reference cost / (1000 × candidate cost)). Every step from zero through that cap is tested. The full-square convention and a causal triangular convention have separate rows. When no exchange occurs in time, the exact fixed-model prefix applies. Rows are dependent. There are 120 switched and 15 fixed comparisons per target and convention, not 135 independent trials. The column phase distinguishes full runs from the additional early audits.
- prefix/*.json contains every affordable training and validation loss up to the cap for a 1,200-step baseline. Identical prefixes can be shared. The original minibatch stream, initialization and full 1,200-step learning-rate schedule are preserved. Validation during replay never influences the updates.
- tables/runs.csv, tables/curves.csv, tables/median_curves.csv and results/*/result.json contain active and bank sizes, optimizer-step losses, per-exchange channel histories, all original evaluations and timing counters. Warm-up, switching and training steps use PyTorch CPU. Each job uses one thread, though multiple jobs shared the machine. Times are perf_counter elapsed seconds, not the sum of CPU time across concurrent jobs. The original full runs supply all cost and speed estimates. Replays and offline diagnostics are separate evaluation work.
- spectra/* stores float64 cumulative energies at every rank 1 to 512 for each of the 12 block matrices at each pair. The arrays oracle and prior correspond to the second and first gradient in the pair. lagged uses both rank-r singular subspaces of the first gradient to capture the second. digests identifies the raw gradient files. Tables gradient_audit.csv, gradient_per_matrix.csv and gradient_summary.csv give selected ranks. All gradients were saved after the backward pass and before clipping. The large raw gradient dumps can be regenerated using the dense training command.
- Weights are in the separate optional checkpoint archive. It contains the final *active* model for each full run. They suffice for evaluation and sampling. They do not contain dormant storage or optimizer state for resuming training.

## Rebuild the tables and check the stored observations

Use a working copy. Run from this folder. The numerical analysis needs only Python and NumPy. The script verifies count formulas, initial tensors and training streams, matching loss histories before each first exchange, channel identities, all overlapping replay checkpoints, and spectral inequalities. It then recreates the CSV files.

    sha256sum --check --quiet SHA256SUMS
    python -B analyze.py

The script report.py generates the PDF from the tables using ReportLab and Matplotlib. The supplied rendering uses IBM Plex Sans and Liberation Serif. The layout may vary with fallback fonts. The calibrated prose and the primary run checks are specific to the supplied experiment. Recheck text and chart scales before using it with other training data.

## Reproduce the training

Python 3.12, Linux x86-64, PyTorch CPU 2.7.1, NumPy 2.3.5, SciPy 1.17.0, Matplotlib 3.10.8, ReportLab 4.4.10. Original data are Tiny Shakespeare from https://raw.githubusercontent.com/karpathy/char-rnn/master/data/tinyshakespeare/input.txt. The runner checks the exact file hash. All symbols occur in the training portion. The script uses ASCII byte IDs ordered by character. Different BLAS libraries, processor instructions or PyTorch kernels can change floating-point results and subsequent rankings.

    python -m venv .venv
    source .venv/bin/activate
    python -m pip install -r requirements.txt
    export OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
    python -B checks.py

For a quick example in an isolated folder, run one dense and one adaptive training job. Shortening the number of steps truncates the original schedule.

    python -B train.py --root demo --steps 125 --terms 42_512_dense_0 42_16_adaptive_100

For the full study, start in a fresh directory. Existing result.json files are skipped by the trainer. The commands below deliberately avoid overwriting the original logs. The serial version is easier to run and can take considerably longer than the original parallel run.

    mkdir ../fresh-shakespeare
    cp *.py input.txt ../fresh-shakespeare/
    cd ../fresh-shakespeare
    python -B train.py --grad grad
    python -B spectrum.py --grad grad
    python -B replay.py
    python -B extend.py
    python -B analyze.py
    python -B weights.py

To parallelize, use separate processes targeting distinct job names. schedule.py lists the five non-dense job groups used in the study. The three dense jobs ran separately. The replay and extended audits support --split and --part for disjoint worker groups. The stored bundle uses identical replay prefixes when the first switch lies at or beyond the last affordable update. The released serial reproduction performs extra final evaluation work on temporary prefix jobs. It omits none of the training or intermediate validation steps. The script spectrum.py also supports --wait during dense training.

## Optional model inspection

Extract the checkpoint archive alongside the code so that results/<job name>/final.pt and result.json are in the same folder. Use Python with PyTorch installed and run the following.

    python -B weights.py
    python -B weights.py --sample 42_128_adaptive_100

The first command reloads every final model and measures the original validation sample. The optional --full flag also checks the complete suffix. Training and sampling do not require network access after setup.

## Scope of inference

The dominant matrix-product FLOP convention counts all linear maps, both attention products and their backward operations. It excludes elementwise kernels, memory movement, optimizer and routing arithmetic. Wall-clock training timings include these overheads. The reported 1,000× test concerns reaching a loss threshold with a training arithmetic budget, not accelerator latency or energy use. The spectral result is a local upper bound on Euclidean gradient projection at the same parameter point. The experiment neither proves that every dimension-shifting algorithm must fail nor estimates savings for production language models.
