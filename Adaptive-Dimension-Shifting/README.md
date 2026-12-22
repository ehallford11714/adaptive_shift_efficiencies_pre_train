# Adaptive dimension shifting in language model training

This archive accompanies the research article by kineteq.ai research. Open the compiled paper in the root directory. The source is article.tex. Figures are stored as vector PDFs and can be regenerated from the included records. The 10-trillion-scale study uses a constructed parameter count and compressed frequency tables. There are no 10-trillion-parameter checkpoints or large-scale model training claims.

## Edit and compile

Run from this directory with a recent XeLaTeX installation. References are in the manuscript, so no bibliography service is needed. The distributed version uses Liberation Serif, IBM Plex Sans and Latin Modern Math. The source falls back to Latin Modern if a text font is missing. Check page breaks after editing or substituting fonts. Use the existing vector figures to compile without Python.

    xelatex -interaction=nonstopmode -halt-on-error article.tex
    xelatex -interaction=nonstopmode -halt-on-error article.tex

## Verify the release

Use a working copy to keep the original outputs unchanged. For file integrity, run the first command before rebuilding anything. The second command uses only Python 3 and bounds the scale example with rational arithmetic. The third uses NumPy for small numerical tests of the spectral inequality and exact tied-head constructions. Numerical tests do not establish the general theorem. The written proof is in Section 4.

    sha256sum --check --quiet SHA256SUMS
    python -B replication/proof/verify_scale.py
    python -B replication/check_bounds.py

## Reproduce the numbers and figures

The data directories retain the original units and scripts from the two supporting studies. The supplied experiment used Python 3.12, CPU PyTorch 2.7.1, NumPy 2.3.5, SciPy 1.17.0 and Matplotlib 3.10.8. For a complete training environment use replication/study/requirements.txt. Summaries and plots only need NumPy and Matplotlib.

    (cd replication/study && python -B analyze.py)
    (cd replication/proof && python -B analyze_proof.py)
    python -B replication/retention/inspect_cohorts.py
    python -B figures.py

- The study directory contains 66 primary runs, the local plan, shared and extra prefixes for the 1,000-fold compute audit, the dense gradient spectra and the earlier analysis. The chart of loss by arithmetic uses tables/median_curves.csv. Main threshold results use tables/crossings.csv and tables/summary.csv.
- The proof directory contains the six exact replays of primary trajectories, interventional scores and dense-score matching analysis. These are replays rather than additional primary trajectories. The per-checkpoint means used in the intervention figure are in data/decisions.csv. The earlier four-proposition supplement and study report can be rebuilt with the directory-specific scripts described in those directories.
- The retention directory contains six additional training runs designed after the primary results were examined. Their directory names denote the first-switch policy. From update 200 onward every such run drops the newest cohort. controls.csv compares them to full adaptive, full random and fixed controls. turnover.csv and next_switch.csv measure turnover on the original runs. All three seeds share a corpus.
- The training data are the public Tiny Shakespeare text distributed by Andrej Karpathy. Its digest is verified by train.py. This release includes original run records and excludes neural model weights and raw full gradient matrices. Stored singular-value energies suffice for the tables.

## Retrain from scratch

Read the two directory-specific README files for the full primary and intervention instructions. The earlier supplementary materials use their original filenames. The analysis and paper require no external service or API key. To independently rerun the six channel-age controls, first move the supplied retention/records directory out of your working copy. The trainer skips records it finds. The corresponding primary runs must remain present to verify that every paired control begins identically.

    export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
    for seed in 42 43 44
    do
      python -B replication/retention/age_control.py "$seed" adaptive
      python -B replication/retention/age_control.py "$seed" random
    done
    python -B replication/retention/inspect_cohorts.py

Strict comparisons are specific to the recorded CPU stack. Other backends can change floating-point operations and selection order. Use relative paths from this archive. No absolute origin paths are required.
