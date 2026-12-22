# Minimum alphabets for Shade Theory

Use Python 3.10 or newer. The exact solver and tests use only the standard library. Run from this directory.

~~~sh
python minimum.py example.json
python test_envelope.py
python test_minimum.py
python shared.py
~~~

## Input and output

D is a nonempty square pseudometric including the slope factor K. Enter exact integers, rational strings such as "3/2", or decimal strings such as "0.25". In Python you can also pass fractions.Fraction objects. The code rejects floating inputs. delta is a positive response spacing and m is the number of intervals, so there are m+1 allowed responses and B=m delta. The state indices start at zero.

* Supply eta to preserve the entire error profile within that nonnegative tolerance. Zero is the default. Supply epsilon instead for the exact pass set at one threshold with 0 ≤ 2 epsilon < delta. The epsilon=0 case asks only which tasks fit exactly.
* k is the exact minimum. blocks and assignment describe the optimum found. code gives the distances between the retained symbols. lifted gives those same distances on original pairs. An entry of "1/2" represents an exact fraction.
* For the full profile, envelope is the smallest equivalent grid geometry E. profile_gap is the maximum change of any optimal error. It equals half the maximum within-block E diameter. A code may have multiple optimal partitions.
* example.json reproduces the four positions in Section 6. At eta=1 a single symbol works for the three-level responses. Change eta to 0 to obtain four symbols. Replace eta by epsilon=0 to obtain two.

The main Python entry points are minimum.minimum(D, delta, m, eta=0), minimum.threshold(D, delta, m, epsilon=0), and shared.shared(trajectory, delta, m, eta). A trajectory is a nonempty list of matrices with the same state order. The shared code fixes one partition and allows a different symbol geometry at each time. shared.py shows the smallest two-time example.

## Why this algorithm is exact

envelope.py computes E from capped shortest-path matrices over a finite set of breakpoints. Only [0, delta] in doubled error needs scanning. An upward-rounded anchor column supplies the remaining lower bound. See its module docstring for the path proof. There are O(n^5) arithmetic operations for a general grid and O(n^3) for a binary profile, before the partition step. Rational bit lengths matter.

For a binary grid take the closed components at 2 eta in E. For a full grid with eta=0 collapse equal rows. In the remaining small examples minimum.py visits set partitions in order of first appearance, merging equal rows, discarding blocks that exceed the allowed diameter and pruning candidates that already use the incumbent number of blocks. It returns one best partition. Worst-case search is exponential or worse. Use the separate certified bounds for large populations. The output code is a distance-to-block vector with the supremum norm, represented by its distance matrix. The implementation recomputes the output envelope to verify the stated gap.

test_envelope.py compares the envelope to direct finite task enumeration over 575 small cases. test_minimum.py checks 105 exact minima by independently trying maps to labeled symbols and compares 30 pass sets. shared.py checks 384 joint minima. examples.csv and example-answer.json are reproducible outputs.

## Larger digit representations

The optional scripts digits_partition.py and shared_digits.py need the neighboring dynamic directory. Install its requirements.txt using a virtual environment. Run digits_partition.py before shared_digits.py. The small distribution includes the necessary replay inputs. The complete proof archive also includes the original training study and the manuscript.

README-digits.md defines the columns of the single-checkpoint files. shared_digits.csv contains one row per seed, condition and time set. shared_digits_summary.csv contains the means and sample standard deviations. Results labeled lower and upper bracket the optimum. The code compares floating-point distances from replayed models, separately from the rational tests. A time set named late uses epochs 10 and 30, endpoints uses 0 and 30, and all uses 0, 1, 3, 10 and 30. The shared assignment must work at each indicated time. Evidence of a gap within a seed requires disjoint bounds.

## Formal correspondence

See GridEnvelope.isometry, GridEnvelope.partition_iff, GridEnvelope.alphabet_eq, GridEnvelope.fine_regime_closed and GridEnvelope.shared_minimum in the full Lean archive. These theorems justify the mathematical criteria. Python execution and floating-point tensor computations are separate empirical checks.
