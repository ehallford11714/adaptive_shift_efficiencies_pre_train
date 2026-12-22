# Flow, boundaries and external forcing

Run from this directory with Python, NumPy and SciPy. The study used the versions in ../dynamic/requirements.txt. No network, model weights or GPU are needed for these analyses.

~~~sh
python channel.py
python closure.py
python heldout.py
python observed.py FlowObserved.check
cmp FlowObserved.check ../../FlowObserved.lean
~~~

## Transport

channel.py regenerates paths.csv (six paths of 513 samples), summary.csv (three times and two grid maxima per path), and resolution.csv (four resolution comparisons per path). The model, which is dimensionless, uses a periodic horizontal coordinate, a free-slip vertical wall at each end, and zero normal tracer flux. The initial scalar is 0.95 cos(2πx). A prescribed horizontal shear reverses at time 1. Each step applies half the discrete diffusion, an exact phase for the displacement increment, then half the diffusion. The vertical finite-volume Laplacian uses cosine modes at cell centers with positive decay rates κ[(2π)² + 4 n² sin²(πj/(2n))]. Independent checks compare the diffusion-free and translation-only exact solutions, and the Shannon integral by quadrature.

* still, plug, shear and both use κ=0.005. plug has uniform translation U=1 and shear uses S=2 j₀,₁ / π. both combines them. The lossless echo uses shear alone. translation is uniform and lossless.
* t ranges from 0 to 2. info is full location mutual information in nats. Q and coarse are full and horizontal quadratic values. hidden is Q minus coarse. access reads x inside a width-1/8 band centered at 1/4. wideband reads both coordinates in the same band. Both predict zero on a miss. The scores are improvements in squared loss over that zero prediction.
* action integrates squared velocity. structure is the discretized integral of squared scalar gradients. net is access minus starting access minus 0.1 times action. mean_re and mean_im give the mean Fourier coefficient. The action is a model cost. It does not measure device instructions or force input.
* resolution.csv reports maximum absolute deviations from 128 cells and 256 steps per unit time on 129 aligned times. The offline HTML lab uses 64 cells and 128 steps per unit for responsive controls. Open Shade-Flow-Lab.html in a web browser with JavaScript enabled.

## Archived model measurements

closure.py uses ../reasoning/results/internal_items.json and the two follow-up NPZ files. For each model and step, the current and next answer bits are defined by margin > 0. In n01 and yes01 the first digit is the current answer and the second is truth. The fields are cell count and next-Yes count. fraction and tv give the best possible empirical total variation fit error for one truth-independent kernel per current site. I_before, I_after, gain and discard are in nats. gain is I(truth; next | current) and discard is I(truth; current | next).

heldout.py predicts the next bit separately at each step, leaving one complete family out and keeping pairs together. The bit column uses the old bit. margin adds the indicator of absolute margin above the training median. oracle adds the true answer instead, and both uses all three. Oracle columns are analysis controls. All scores are mean log losses in nats. These are descriptive checks on archived inputs.

observed.py generates the Lean count tables from closure.csv. The formal proof verifies the exact rational minimum distances given those counts. It does not certify extracting tensors or modeling assumptions. No new language-model inference was used in this extension.
