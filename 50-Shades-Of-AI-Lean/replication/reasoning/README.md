# Reasoning experiments

These studies use synthetic questions and the two frozen public checkpoint revisions in checkpoints.json. No model weights, model source code or personal records are redistributed. The supplied NPZ files include measured paths, per-prefix cue states, log odds, answer probability mass and discrete token identifiers where applicable. Read them with NumPy using its default allow_pickle=False. All item indices start at zero.

## Reproduce tables and proof inputs offline

With Python 3.12, NumPy, SciPy, scikit-learn and threadpoolctl at the versions in requirements.txt, run this from replication/reasoning.

~~~sh
python recheck.py
~~~

This recreates the reports in a temporary directory and compares them with the shipped files. It regenerates WorkData.lean from saved FP32 vectors, without invoking the models. Floating-point decoding and optimizers can differ across CPUs. File-byte comparisons are strict. The integer witness check is separate.

## Recreate the neural runs

Use an isolated Python 3.12 environment on a CPU machine with at least 10 GB available memory. The reference host used the Linux x86-64 PyTorch 2.7.1+cpu wheel. Use the matching CPU build for closest agreement. Fetch requires internet access and about 1.3 GB for public checkpoints. A new output directory protects the original measurements.

~~~sh
python -m pip install torch==2.7.1 --index-url https://download.pytorch.org/whl/cpu
python -m pip install -r requirements.txt
python fetch.py models
export MALLOC_ARENA_MAX=2
export HF_HUB_OFFLINE=1
mkdir -p new
for name in qwen smol
do
    python runner.py "$name" "models/$name" new
    python follow.py "$name" "models/$name" new
    python validate.py "$name" "models/$name" new audit
    python validate.py "$name" "models/$name" new patch
done
python analyze.py new
python follow_analysis.py new
~~~

Run unmodified under normal Python, without disabling assert statements. The library defaults are used for masked SDPA and rotary positions, with a fixed 64-slot padded prefix. The Qwen library can log a sliding-window advisory. The pinned config disables sliding-window use, the entire context fits into the cache, and the instrumented attention calls use the complete prefix. The manually encoded chat turn has no system prompt. Tokenization of the evidence line deliberately separates its final value so all variants have five positions.

## Files and semantics

- tasks.py builds four families with 20 positive/negative pairs each and a separate balanced missing-input population. Rows are ordered according to the saved JSON files. The designated primary arm is randomized in balanced truth-by-family strata. Every item is also evaluated at each depth on a separate cache branch. protocol.md describes the initial local plan, without claiming public preregistration.
- runner.py records the initial greedy, period and continuous feedback trajectories, and the missing, irrelevant and reveal controls. Branch order is shuffled by batch. The initial greedy run intentionally has fixed length even after chat delimiters. Interpret it as a diagnostic. follow.py applies an explanatory prefix, truncating before a delimiter. All 320 follow-up trajectories reached eight updates. The eight monitored token variants and IDs are in the flags files.
- Each results file starts with the short model name. The model JSON records configuration, host, tokens and collector process peak RSS in KiB. times files give elapsed batch milliseconds and aggregate main-cache payload in bytes. In each, prefill_ms is repeated for all rows in a batch. Do not add it repeatedly. The batch runs overlapped other work. The separate latency files measure 12 single-item blocks after a warm-up and include no readout calls. Shared-host time is inherently variable.
- validate.py audit counts linear products from module hooks and attention products from observed attention shapes. It checks the main cache size and one uncached scoring call. The measured main path includes a full vocabulary projection after each consumed token. The three-position cue uses one vocabulary projection. Its causal count can be smaller than a masked rectangular kernel. The arithmetic counts are algorithmic, not hardware counters.
- validate.py patch replays follow-up prefixes with the recorded token IDs, never a fresh sample. At the halfway decoder block it replaces just the last cue row with a vector from the next question pair in the same five-pair cycle. Each item has an untouched, self, same-label and opposite-label condition at k=0 and k=8. Untouched and self-copy logits must agree exactly. The archived self margins and reference margins include small replay differences due to batch size and ordering.
- analyze.py and follow_analysis.py fit fixed-regularization probes, compute geometry, and evaluate costs. Grid and family CSVs report performance. Each margins CSV includes individual held-out predictions. probe is trained on other families; within uses five pair-preserving folds mixing families. The secondary target separates order and sum from chain and list. Probe labels are shuffled once within family as a negative control. Resampling keeps probes fixed and uses 5,000 draws by paired units within each family. The patch contrast resamples whole cycles. Patch and timing summaries appear in the model's internal_analysis.json under follow_patch0, follow_patch8 and latency. The clean comparison is in follow_analysis.json. For policies, choices are zero-based indices selected in the other families for each held-out family, ordered chain, list, order, sum. Fixed candidates are 0 through 8; thresholds are 0, 0.5, 1, 2, 4 and infinity. The first minimum breaks ties. Loss price units are nats per billion MACs.
- Geometry uses individual unit vectors. cue and path are respectively after and before adding the answer cue. Pick one row per step for an exact lower distance witness. witness.py clears a separate positive power-of-two denominator per vector, computes norms and dot products as exact integers, and verifies sufficient inequalities after rounding the candidate down and capping it at 1.414. The winning item need not be proved maximal. The Lean input is a conditional certificate for the represented rows. The inference engine and extraction step remain outside the proof.
