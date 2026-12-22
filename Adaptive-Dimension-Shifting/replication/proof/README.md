# Dimension shifting at ten trillion

The proof supplement and verification package address two different questions. The scale result is mathematical. The intervention data come from six small CPU training replays. No trillion-scale training was performed. The count tables define two synthetic finite next-token evaluation problems. They also specify stationary Markov sources for evaluating expected loss with longer histories. The threshold was chosen to match the numerical value used on Tiny Shakespeare. A nat per character on that corpus and a nat per token on another vocabulary need not have the same task meaning.

## Check the theorem's arithmetic

Python 3 alone suffices. From the extracted directory, with assertions enabled, run

    python verify_scale.py

This checks the architecture and integer counts, computes intervals enclosing the logarithms with exact fractions, and verifies strict separation from 2.30. The printed numbers are rounded outwards. The verifier checks constants in the written proof. It does not enumerate ten trillion targets or formally verify the linear algebra in a proof assistant. The corpus is completely specified by the row counts, so enumerating it is unnecessary.

## Inspect the empirical results

The reference directory contains original Tiny Shakespeare monitoring curves and the six records from the earlier 66-run study that were used for controlled interventions. The experiment follows the nanoGPT character-level design and uses the original public Tiny Shakespeare corpus from https://github.com/karpathy/char-rnn/tree/master/data/tinyshakespeare . The analysis runs offline with the standard library.

    python analyze_proof.py

This regenerates cost.csv, decisions.csv, paths.csv and summary.csv in data. The strict comparison uses each dense model's actual loss at its first crossing as the replacement target. The table contains successful crossings only. Missing targets for the width-64 fixed strict control can be checked directly in reference/curves.csv. Loss at the first crossing can fluctuate. For example, the original 2.30 target was missed again once at step 750 on adaptive seed 43. All subsequently logged measurements for adaptive width 128 stayed below the stricter targets after reaching them.

## Replay the neural interventions

Use Python 3 with the CPU dependencies in requirements.txt. Linux CPU, single-thread PyTorch 2.7.1+cpu was used for the recorded results. In a working copy run

    python -m pip install -r requirements.txt
    python -B fork.py
    python -B analyze_proof.py
    python -B render.py

The replay retrains three adaptive and three random runs, 1,200 updates each. It replaces per-seed CSVs in data. A strict assertion compares all original training and monitored losses, selections and full validation scores. Different hardware can produce small floating-point differences. Run one seed and policy with "python -B fork.py 42 adaptive". The report renderer uses ReportLab and Matplotlib. Font substitutions can change line wrapping. The rendered PDF is supplied separately. The accompanying data were computed using training code in train.py and routing.py. The render and replay scripts do not require previous archives or model checkpoints.

At each switch on the adaptive trajectory, the fork scores the same incoming indices given the original retirement, 16 random retirements, or a retirement of the highest scores (18 scores total). The unswitched score is the pre column. Each intervention affects only the immediate validation prediction. The exact live weights are restored before continuing along the original training path. No alternative changes the optimizer. The six training trajectories are checked against reference records. In the random replay, only the actual random switch is scored. The next_energy field is the share of squared tied-embedding gradient on the next training batch, at the pre-switch weights, lying on the channels selected for retention. This extra diagnostic never enters the live score. All losses in these comparisons use the same 4,096 held-out targets. The three seeds reuse one corpus, and the 528 random draws are clustered within 33 checkpoints. This is a follow-up control on the original runs, not independent replication on a new corpus.

## Prior work

Yang, Dai, Salakhutdinov and Cohen, Breaking the Softmax Bottleneck, ICLR 2018, https://arxiv.org/abs/1711.03953 . The report derives a quantitative lower bound for a specific symmetric next-token distribution. This is not a priority claim.
