# Adaptive shift efficiencies and Shade Theory

kineteq.ai research. Two related preprints, with source, Lean proofs, and replication materials.

## Papers

- [Adaptive-Dimension-Shifting.pdf](Adaptive-Dimension-Shifting.pdf) — adaptive width during language-model training
- [50-Shades-Of-AI.pdf](50-Shades-Of-AI.pdf) — usable information, compression, and access

## Adaptive dimension shifting

The study asks whether a transformer can train more cheaply by changing which stored channels are active, while keeping active width fixed.

- Narrower matrix work saved arithmetic at a matched loss. On Tiny Shakespeare, adaptive width 128 reached 2.30 nats per character with a median **5.13×** reduction in estimated training matrix FLOPs versus width 512. Fixed widths 128 and 64 reached **5.31×** and **11.81×**.
- Gradient-guided replacement disrupted predictions less than random replacement. Most newly admitted channels were dropped at the next exchange: **478 of 480**.
- Follow-up controls that kept the first survivors and recycled the newest channels reproduced all three adaptive crossing times. The runs support a benefit from lower active width, with little evidence that repeated rescoring beats a stable channel set.
- A thousandfold compute target failed. Width 16 never reached 2.30 within the allowed budget.
- Parameter count and token count alone do not guarantee equal loss. A spectral bound ties missing directions in centered log probabilities to excess cross-entropy for an affine softmax head. Two synthetic sources with \(10^{13}\) targets illustrate that limit.

The Shakespeare runs use three seeds and one short-context corpus. They do not test the rank obstruction, which is silent at width 128 on a 65-character alphabet.

## 50 Shades of AI

Shade Theory measures a representation by the errors a restricted reader can still make.

- For grid tasks, a reconstructed pseudometric records which distinctions a reader can demand. A partition preserves the error profile to tolerance \(\eta\) exactly when every block has diameter at most \(2\eta\).
- On held-out digit images, training allowed substantial compression: five-level tasks at tolerance 0.25 needed about 351–358 symbols at initialization and 183–204 after training.
- A fall in loss can come from new evidence or from better access to evidence already present. Transport, projection, and dissipation separate those mechanisms.
- A language-model answer can omit context that still affects the next decision.
- Two conditional links from next-token loss to a capability index can agree at reference sizes and still give incompatible forecasts for reaching 200. A parameter equivalent needs a calibrated link and a measured inference cost.

## Layout

| Path | Contents |
| --- | --- |
| `Adaptive-Dimension-Shifting/` | Article source, figures, and training/replication code |
| `Adaptive-Dimension-Shifting-Lean/` | Lean proofs for the adaptive-shift theorems |
| `50-Shades-Of-AI-Lean/` | Lean proofs, earlier editions, and Shade Theory replication |
| `*.zip` | Original source and Lean archives |

Build and verification instructions are in the nested READMEs.
