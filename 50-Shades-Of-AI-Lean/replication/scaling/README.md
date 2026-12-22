# 50 Shades Of AI · score and resource calculations

From this directory run `python scenarios.py` with Python 3.11 or later. The script uses the standard library and recomputes the tables, checks the analytic identities and verifies the strict integer threshold. Open `Shade-Scaling-Lab.html` in a browser for interactive changes to the scenarios. The browser runs locally. Use the decimal results in checks.json for precision near a threshold.

## Reading the outputs

* table.csv gives the parameter contribution alone, the two-term model at 20 tokens per parameter and its compute-optimal schedule. N counts dense parameters, D counts training tokens, C approximates pretraining FLOPs and L is loss in nats per token.
* curves.csv compares the log and bounded score links and the sensitivity to adding the finite-data term at fixed link coefficient.
* sensitivity.csv varies the assumed score gain per decade. shifts.csv applies hypothetical score offsets at fixed slope.
* irt.csv gives illustrative item response means and sufficient loss thresholds. These are model calculations.
* checks.json contains the real-valued boundary, least integer strictly above it, loss contributions, cost comparisons and alternative score ceiling.

The default scenario sets the score at 110 for 100 billion parameters and assumes a 20-point gain per decade. It has no fitted relationship to any specific model. The cost rule 6ND omits failed runs, post-training, evaluation and inference. A threshold reached by a score function in the paper gives no guarantee that a deployed model reaches the same score.
