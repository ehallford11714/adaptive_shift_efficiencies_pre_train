# 50 Shades Of AI · research edition 0.7

*Information, compression and the dynamics of access* examines what can be gained from a change of representation, acquiring new evidence, fitting a better decoder or taking another step. The article is in manuscript/. Its single TeX file contains the diagrams, data plots and bibliography. Compile with Tectonic. Earlier editions 0.2, 0.3, 0.4, 0.5 and 0.6 are in supplement/ for comparison.

## Proofs

Use elan with the pinned Lean and mathlib release v4.19.0. From this directory, with network access for the first dependency installation, run

```sh
lake update
lake exe cache get
lake build
lake env lean -j2 -DwarningAsError=true Audit.lean
```

The verification environment used the matching tagged dependency and its pinned packages from a local cache. The distributed project points to upstream git. It excludes the local manifest and machine-specific build products. The source modules were compiled with Lean warnings treated as errors and the complete project also passed a Lake build. The local override produces a Lake dependency source-kind advisory. There was no compiler error.

Shade.lean imports 115 proof modules. The 1,294 public theorems and lemmas include intermediate results. Lean also checks 29 private lemmas. The audit processed the entries of Audit.lean in eight batches and verified the results against the ordered declaration list. Every public entry uses at most propext, Classical.choice and Quot.sound. The report is verification.txt and the source index is declarations.tsv. No proof placeholders or custom axioms were used.

## New in this edition

Sections 28–30 examine the assumptions needed to convert a score into a dense parameter equivalent and a training budget. The seven Scale modules add 75 public results. ScaleBridge covers the inverse score functions and strict integer crossing. ScaleIRT covers the relation between a loss cutoff and accuracy. ScaleOptimal optimizes the two-term loss model. ScaleAccess and ScaleStorage separate improvement in access from storage requirements. ScaleFrontier studies feasible budgets and ScaleUpdate separates a penalized objective from a hard movement budget. The proofs establish conditional results. The proposed score anchors and gains per decade remain assumptions.

See replication/scaling/README.md for the reproducible tables and offline calculator.

## Partitions and flow from edition 0.6

The ten Part modules add 99 public declarations. Begin with PartEnvelope.lean for the exact grid isometry, smallest geometry, partition criterion and minimum symbol count. PartEdge.lean includes the boundary of the real-response regime. PartTrajectory.lean gives the common-assignment theorem. PartZero.lean covers preserving only the feasible tasks. See replication/partition/README.md for the exact solver, independent tests and digit runs.

The ten Flow modules add 156 public declarations. FlowMix and FlowLog derive the observer balance. FlowBoundary and FlowWind address finite transport and energy. FlowFrontier and FlowGust prove the motion and uncertainty limits. FlowEfficiency derives the exchange and stopping results. FlowExample, FlowTest and FlowObserved cover finite examples and the archived model answer tables. The smooth PDE analysis is a written calculation. See replication/flow/README.md and the offline lab in that directory.

## Computation, learning and reasoning

The paper covers the mathematical assumptions, proofs, experiments, controls and limitations. The following entry points omit the ShadeInfo namespace prefix.

| File | Claims and proof entry points |
| --- | --- |
| WorkAccess.lean | Retained information, saturated readers, reversible and approximate decoder transport, fitted transcript bound. WorkAccess.fitted_ceiling identifies the exact slack. |
| WorkStop.lean | Replay up to a realized stopping time, expected price, stopping certificate, and a timing side channel. WorkStop.adaptive_stop and WorkStop.timing_example. |
| WorkParity.lean | An invertible rewrite and acquisition give equal log-risk reductions. Parity.equal_improvement. |
| WorkLearning.lean | Prefix risk and effort, energy threshold, min-entropy form of the mean price. Learning.refit_movement_threshold and MassCost.entropy_minimum. |
| WorkProbe.lean | Exact worst-case ambiguity for interventions outside an observed table and a perfect-probe example. Probe.worst_risk_gap and Probe.no_observational_rule. |
| WorkCost.lean | Primitive certificates, arithmetic and bandwidth caps, stationary padding. WorkCost.work_chain, WorkCost.hardware_dominance and WorkCost.arbitrary_cost. |
| WorkWrite.lean | Minimum serial-write count and a sharp family with equal geometry but different costs. Write.minimum and Write.copies_count. |
| WorkDecode.lean | Dense products, logical KV consumption, geometric lower bound and conditional time bound. Decode.required_work and Decode.quadratic_floor. |
| WorkBall.lean | Joint lower bound from normalized paths and the cost of a terminal answer. DecodeBall.joint_work and DecodeBall.with_cue_closed. |
| WorkPolicy.lean | Repeated inspection overhead, comparisons, stopping implications. WorkPolicy.checked_overhead and WorkPolicy.stop_all. |
| WorkPair.lean | Binary balanced evidence diagnostics and change of score under a different control. WorkPair.balanced_gain and WorkPair.control_decomposition. |
| WorkWitness.lean | Integer certificates of normalized distance and work floor. Witness.path_lower and Witness.mac_floor. |
| WorkData.lean | Generated 16-row witness input, exact decoder charges and conditional path lower bounds for the supplied observations. Measured.qwen_counts and Measured.smol_counts. |

The archive contains measured arrays, all per-item scores, group-level uncertainty calculations, hidden-state interventions, shape counts and timing logs in replication/reasoning. See its README.md for step-by-step commands. To repeat offline numerical analysis and regenerate the exact integer Lean input from the stored arrays, run the following with the Python numerical dependencies listed in replication/reasoning/requirements.txt.

~~~sh
cd replication/reasoning
python recheck.py
~~~

The two model checkpoints are public and downloaded by pinned digest for a fresh inference run. We did not bundle their weights. The proofs concern the formalized mathematical models and the stated numerical inputs. They do not verify the Python computation or infer universal claims about language-model cognition. Measured timings are specific to the host. The first prompt often ended immediately. Interpret its post-boundary scores only as a diagnostic. Follow-up runs use a distinct reasoning lead-in and stop before a chat boundary.

## Dynamics in the previous edition

All abbreviations below omit the namespace prefix ShadeInfo. Theorem names and file locations are indexed in declarations.tsv.

| File | Results |
| --- | --- |
| DynLedger.lean | Information, content and log-loss decompositions, attainable ceiling, excess risk, full trajectory, repeated observations and transcript bound |
| DynPath.lean | Directed gains, path length, task changes and equality for a single maximizing task or pair |
| DynInterpolation.lean | Common embeddings, minimum aligned movement and constant-speed interpolation |
| DynFactor.lean | Exact deterministic path criterion including fiber preservation |
| DynFrontier.lean | Simultaneous scalar error frontier, individual movement allowances and family-wide feasibility |
| DynMass.lean | Exact minimum mean displacement over feasible universal transformations |
| DynHorizon.lean | Sequential attainability and stopping with a fixed price per step |
| DynLearning.lean | Quadratic action, residual identity and optimal feature schedule |
| DynPrice.lean | Price of another planned update and first-threshold optimality |
| DynDecision.lean | Finite outcome policies, Bellman equation, stopping certificates and a delayed benefit example |

### Assumptions

* In the information balance, the state update is deterministic given the current state and an observation on the positive-mass support. The source law and target are fixed. The algebraic subtraction identity also holds without this assumption, while interpreting discarded information as nonnegative requires it.
* In the geometry results, all examples are aligned and the response is real. A unit slope in the scaled metric represents any chosen nonnegative slope in the original metric. A freely chosen high-dimensional supremum-norm embedding is permitted in the attainability results. Each state can move, but a deterministic update cannot split a previously merged fiber. The weighted cost uses probabilities of occupied labels.
* The learning objective assumes that every occupied label may have its own scalar feature. Its conditional mean is known. The fitted schedule over a planned horizon is an oracle benchmark.
* Geometric movement, prediction loss, feature energy and runtime are different quantities. Compare only after specifying their units and a conversion rule. The decoder schedule in Sections 17 and 18 states which costs are counted. The model-specific measurements appear in Section 20.
* Terminal cost in the stopping model is an input to the decision problem. The optimality proof concerns that model. It does not estimate the transition probabilities.

## Dynamic replication

Run the scripts from a writable directory in a clean Python environment. No network access is needed to obtain data after installing the required packages. The main run used Python 3.12.16. The file replication/dynamic/requirements.txt pins the numerical dependencies.

```sh
cd replication/dynamic
python -m pip install -r requirements.txt
python digits.py
python sensitivity.py
```

The dataset is the 1,797-example handwritten digit subset included with scikit-learn, credited in the article to E. Alpaydin and C. Kaynak. Data source DOI 10.24432/C50P49. The original dataset is not bundled here.

1. The digit-stratified partition uses scikit-learn train_test_split with seeds 1729 and 1730. The first 900 rows selected train the representation. A further 448 fit the logistic probe. The final 449 are used to evaluate both metrics. The rows are recorded by role in partition.csv.
2. A 64–32–10 network uses tanh and softmax. The two weight matrices have independent centered Gaussian entries of variance 2/(fan-in + fan-out) and biases start at zero. Initializations use NumPy default_rng seeds 0 through 9. Training uses Adam with step size 0.01, beta values 0.9 and 0.999, epsilon 1e-8, no weight decay, shuffled batches of 64 and a final partial batch. Each matched control trains on a fixed permutation of the training labels using seed 10000 plus the training seed. The true parity labels for probe fitting and evaluation never change.
3. The probe is a penalized binary logistic fit by L-BFGS-B with a free intercept. The center and root mean square feature radius are estimated only on the probe-fit partition. Predictions on the evaluation partition are scored in nats. Uniform error instead uses the true evaluation parity labels in the exact pair formula for that finite cloud. There are 100,576 pairs, of which 50,394 have opposite parity.
4. checkpoints.csv contains one row per arm, seed and checkpoint. aggregate.csv contains seed means and sample standard deviations. digits.json records changes and paired contrasts. For all loss columns, a negative final-minus-initial change means improvement. observed_uniform_gain uses initial minus current error to match the paper's gain convention.
5. The supplementary scale and split checks repeat the initial and final measurements on split indices 0 through 4. Index 0 reproduces the main run. For split i use random states 1729+2i and 1730+2i. fixed_error always uses the starting feature radius, and uniform_error uses the current radius. sensitivity.csv has individual rows. sensitivity_summary.csv contains mean changes and counts. Images overlap between splits. These are checks of sensitivity to analysis choices, with no independent external evaluation.

Numerical results can vary slightly with the BLAS implementation. The archived values are computational evidence, separate from the Lean audits. The distinction between a fitted probe and an optimal uniform decoder is intentional. These measurements provide no causal claim about model internals.

## Previous material and integrity

From the root directory, run the following commands for the finite-grid tables.

```sh
cd replication
python enumerate_profiles.py
python check_resolution.py
```

These two scripts require only the Python standard library. The retained supplement/Information-Edition-0.3-README.md describes the digit-string encoding of grid-task profiles in profiles.csv. Here “digit-string” refers to enumerated labels on four states. The handwritten image study is independent of this calculation.

The earlier calibration calculations in supplement/ are optional. check_quantile.py uses only the standard library. symmetric3.py uses SymPy 1.14.0. Their written and computational estimates go beyond the intervals for the dimension constants established in Lean.

SHA256SUMS records all delivered files other than itself relative to this project directory. Before modifying the project, run `sha256sum -c SHA256SUMS`.
