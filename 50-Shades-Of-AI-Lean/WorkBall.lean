import WorkDecode

/-!
# Geometric certificates on a bounded trajectory and an answer suffix

Every representation lies in one fixed closed ball in a common metric.
At most its diameter can be travelled in one update. A pair's separation
is between zero and the diameter, so the profile cost of one update is
at most the radius. Combining both measurements certifies a lower bound
on the number of positions actually processed by a fixed decoder.

The final three-token cue is processed causally and only its last position
uses the vocabulary projection. This counts mathematical causal pairs,
even if an implementation evaluates a masked rectangle.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.DecodeBall
open Finset Path Decode

variable {X A : Type*} [Fintype X] [Nonempty X] [PseudoMetricSpace A]
  {p : ℕ → X → A} {k i j : ℕ} {r : ℝ} {c : A}

def InBall (p : ℕ → X → A) (k : ℕ) (c : A) (r : ℝ) : Prop :=
  ∀ t ≤ k, ∀ x, dist (p t x) c ≤ r

omit [Fintype X] [Nonempty X] in
theorem diameter (h : InBall p k c r) (hi : i ≤ k) (hj : j ≤ k) (x y : X) :
    dist (p i x) (p j y) ≤ 2*r := by
  have htri := dist_triangle (p i x) c (p j y)
  rw [dist_comm c (p j y)] at htri
  linarith only [htri, h i hi x, h j hj y]

theorem movement_cap (h : InBall p k c r) (hi : i ≤ k) (hj : j ≤ k) :
    movement (p i) (p j) ≤ 2*r :=
  sup'_le _ _ (fun x _ => diameter h hi hj x x)

theorem cost_cap (h : InBall p k c r) (hi : i ≤ k) (hj : j ≤ k) :
    cost (p i) (p j) ≤ r := by
  apply (cost_le_iff _ _ _).mpr
  intro x y
  exact abs_sub_le_iff.mpr
    ⟨(sub_le_self _ dist_nonneg).trans (diameter h hj hj x y),
     (sub_le_self _ dist_nonneg).trans (diameter h hi hi x y)⟩

/-- A certificate using only the initial and final metric certifies at most
one step under the radius bound, regardless of how many were executed. -/
theorem endpoint_ceiling (h : InBall p k c r) (hr : 0 < r) :
    ⌈cost (p 0) (p k) / r⌉₊ ≤ 1 := by
  apply Nat.ceil_le.mpr
  rw [Nat.cast_one, div_le_iff₀ hr, one_mul]
  exact cost_cap h (Nat.zero_le _) le_rfl

/-- Sum of the larger normalized reading at each transition. -/
def joint (p : ℕ → X → A) (k : ℕ) (r : ℝ) : ℝ :=
  ∑ t ∈ range k, max (movement (p t) (p (t+1)) / (2*r))
    (cost (p t) (p (t+1)) / r)

/-- Combined certificate when only the two path totals are recorded. -/
def steps (p : ℕ → X → A) (k : ℕ) (r : ℝ) : ℕ :=
  ⌈max (total movement p k / (2*r)) (total cost p k / r)⌉₊

theorem steps_le_joint (p : ℕ → X → A) (k : ℕ) (r : ℝ) :
    steps p k r ≤ ⌈joint p k r⌉₊ := by
  apply Nat.ceil_mono
  unfold total joint
  rw [sum_div, sum_div]
  exact max_le (sum_le_sum (fun _ _ => le_max_left _ _))
    (sum_le_sum (fun _ _ => le_max_right _ _))

theorem joint_steps (h : InBall p k c r) (hr : 0 < r) :
    ⌈joint p k r⌉₊ ≤ k := by
  apply Nat.ceil_le.mpr
  calc
    _ ≤ ∑ _t ∈ range k, (1:ℝ) := by
      apply sum_le_sum
      intro t ht
      have ht' := mem_range.mp ht
      apply max_le
      · rw [div_le_iff₀ (by positivity : 0 < 2*r), one_mul]
        exact movement_cap h ht'.le (Nat.succ_le_of_lt ht')
      · rw [div_le_iff₀ hr, one_mul]
        exact cost_cap h ht'.le (Nat.succ_le_of_lt ht')
    _ = _ := by simp

theorem ball_steps (h : InBall p k c r) (hr : 0 < r) :
    steps p k r ≤ k :=
  (steps_le_joint p k r).trans (joint_steps h hr)

theorem ball_work (a : Shape) (s : ℕ) (h : InBall p k c r) (hr : 0 < r) :
    macs a s (steps p k r) ≤ macs a s k :=
  macs_mono a s (ball_steps h hr)

theorem joint_work (a : Shape) (s : ℕ) (h : InBall p k c r) (hr : 0 < r) :
    macs a s ⌈joint p k r⌉₊ ≤ macs a s k :=
  macs_mono a s (joint_steps h hr)

/-- Causal score positions per query head for a three-position suffix. -/
def cuePairs (n : ℕ) : ℕ :=
  ∑ t ∈ range 3, (n+t+1)

theorem cue_pairs (n : ℕ) : cuePairs n = 3*n+6 := by
  unfold cuePairs
  rw [sum_range_succ, sum_range_succ, sum_range_succ, range_zero, sum_empty]
  ring

/-- The argument n counts all positions cached before the answer cue. -/
def cue (a : Shape) (n : ℕ) : ℕ :=
  (∑ t ∈ range 3, a.L * blockMACs a (n+t+1)) + a.d*a.V

theorem cue_cost (a : Shape) (n : ℕ) :
    cue a n + 2*a.d*a.V = macs a n 3 := by
  unfold macs stepMACs cue
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul]
  ring

theorem cue_sub (a : Shape) (n : ℕ) :
    cue a n = macs a n 3 - 2*a.d*a.V := by
  rw [← cue_cost, Nat.add_sub_cancel]

/-- k incremental positions with one output each and a final three-token
cue with one output in total. No prefill is included. -/
def withCue (a : Shape) (s k : ℕ) : ℕ :=
  macs a s k + cue a (s+k)

theorem with_cue_closed (a : Shape) (s k : ℕ) :
    withCue a s k = macs a s (k+3) - 2*a.d*a.V := by
  have h : withCue a s k + 2*a.d*a.V = macs a s (k+3) := by
    rw [withCue, add_assoc, cue_cost, macs_closed, macs_closed, macs_closed]
    ring
  rw [← h, Nat.add_sub_cancel]

theorem with_cue_mono (a : Shape) (s : ℕ) (hjk : j ≤ k) :
    withCue a s j ≤ withCue a s k := by
  rw [with_cue_closed, with_cue_closed]
  exact Nat.sub_le_sub_right (macs_mono a s (Nat.add_le_add_right hjk _)) _

theorem ball_with_cue (a : Shape) (s : ℕ) (h : InBall p k c r) (hr : 0 < r) :
    withCue a s (steps p k r) ≤ withCue a s k :=
  with_cue_mono a s (ball_steps h hr)

theorem joint_with_cue (a : Shape) (s : ℕ) (h : InBall p k c r) (hr : 0 < r) :
    withCue a s ⌈joint p k r⌉₊ ≤ withCue a s k :=
  with_cue_mono a s (joint_steps h hr)

end ShadeInfo.DecodeBall
