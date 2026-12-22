import WorkBall

/-!
# Paying for repeated answer checks

An already cached prefix of length s is followed by k generated positions.
Before the first and after every generated position a separate branch scores
the three-position answer cue. Its cache entries are discarded on continuation.
The main prefix is reused. This model bills each dense projection as in
WorkDecode and counts no separate cost for the controller, cache management
or prefill. The last check supplies the returned score. There is no additional
terminal query.

The identities hold for each realized stopping index. Matched replay charges
only a terminal cue at that same index. It is a comparison oracle when the
index was selected from the checks themselves. A test for optimal stopping
requires a uniform bound for all continuations under comparison.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.WorkPolicy
open Finset Decode DecodeBall

/-- Checks before the terminal one. -/
def overhead (a : Shape) (s k : ℕ) : ℕ :=
  ∑ j ∈ range k, cue a (s+j)

/-- k updates, with checks at 0 through k inclusive. -/
def checked (a : Shape) (s k : ℕ) : ℕ :=
  macs a s k + ∑ j ∈ range (k+1), cue a (s+j)

/-- Additional work to extend an already checked prefix by one update. -/
def increment (a : Shape) (s j : ℕ) : ℕ :=
  stepMACs a (s+j) + cue a (s+j+1)

theorem cue_affine (a : Shape) (s j : ℕ) :
    cue a (s+j) = cue a s + 6*a.L*a.d*j := by
  apply Nat.add_right_cancel (m := 2*a.d*a.V)
  rw [cue_cost, add_right_comm (cue a s), cue_cost, macs_closed, macs_closed]
  ring

theorem overhead_closed (a : Shape) (s k : ℕ) :
    overhead a s k = k * cue a s + 3*a.L*a.d*k*(k-1) := by
  induction k with
  | zero => simp [overhead]
  | succ k ih =>
    unfold overhead at ih ⊢
    rw [sum_range_succ, ih, cue_affine, Nat.succ_sub_one]
    cases k with
    | zero => simp
    | succ n =>
      rw [Nat.succ_sub_one]
      ring

theorem checked_split (a : Shape) (s k : ℕ) :
    checked a s k = withCue a s k + overhead a s k := by
  unfold checked withCue overhead
  rw [sum_range_succ, add_comm _ (cue a (s+k)), add_assoc]

theorem checked_overhead (a : Shape) (s k : ℕ) :
    checked a s k - withCue a s k = overhead a s k := by
  rw [checked_split, Nat.add_sub_cancel_left]

theorem checked_zero (a : Shape) (s : ℕ) :
    checked a s 0 = withCue a s 0 := by
  simp [checked_split, overhead]

theorem checked_step (a : Shape) (s k : ℕ) :
    checked a s (k+1) = checked a s k + increment a s k := by
  unfold checked increment macs
  rw [sum_range_succ, sum_range_succ (n := k+1), ← add_assoc s k]
  ring

theorem checked_mono (a : Shape) (s : ℕ) {j k : ℕ} (h : j ≤ k) :
    checked a s j ≤ checked a s k := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    rw [checked_step]
    exact ih.trans (Nat.le_add_right _ _)

/-- At each extra position the marginal MAC count increases by 8Ld:
2Ld from ordinary attention and 6Ld from the three cue positions. -/
theorem increment_affine (a : Shape) (s j : ℕ) :
    increment a s j = increment a s 0 + 8*a.L*a.d*j := by
  unfold increment
  rw [add_zero, add_right_comm s j 1, cue_affine a (s+1) j, step_macs, step_macs]
  ring

/-- Scalar price multiplied by the dense MAC count, in the same units
as the terminal loss. -/
def score (price loss : ℝ) (work : ℕ) : ℝ := loss + price * (work : ℝ)

theorem benefit_iff (price newLoss oldLoss : ℝ) (newWork oldWork : ℕ) :
    score price newLoss newWork < score price oldLoss oldWork ↔
      price * ((newWork : ℝ) - oldWork) < oldLoss - newLoss := by
  unfold score
  constructor <;> intro h <;> linarith only [h]

theorem matched_iff (a : Shape) (s k : ℕ) (price monitored replay : ℝ) :
    score price monitored (checked a s k) < score price replay (withCue a s k) ↔
      price * (overhead a s k : ℝ) < replay - monitored := by
  rw [benefit_iff, checked_split, Nat.cast_add, add_sub_cancel_left]

theorem direct_iff (a : Shape) (s k : ℕ) (price monitored direct : ℝ) :
    score price monitored (checked a s k) < score price direct (withCue a s 0) ↔
      price * ((checked a s k : ℝ) - checked a s 0) < direct - monitored := by
  rw [benefit_iff, checked_zero]

theorem matched_dominates (a : Shape) (s k : ℕ) {price : ℝ} (hp : 0 ≤ price) (loss : ℝ) :
    score price loss (withCue a s k) ≤ score price loss (checked a s k) := by
  rw [← not_lt, matched_iff, sub_self]
  exact not_lt.mpr (mul_nonneg hp (Nat.cast_nonneg _))

/-- A finite collection of realized stops can be compared without assuming
the stopping index is independent of the individual losses. Summing both
sides is equivalent to comparing equally weighted means for a nonempty set. -/
theorem matched_sum_iff {I : Type*} (items : Finset I) (a : Shape)
    (s stop : I → ℕ) (price : ℝ) (monitored replay : I → ℝ) :
    (∑ i ∈ items, score price (monitored i) (checked a (s i) (stop i))) <
      (∑ i ∈ items, score price (replay i) (withCue a (s i) (stop i))) ↔
    price * (∑ i ∈ items, (overhead a (s i) (stop i) : ℝ)) <
      ∑ i ∈ items, (replay i - monitored i) := by
  have he :
      (∑ i ∈ items, score price (replay i) (withCue a (s i) (stop i))) -
      (∑ i ∈ items, score price (monitored i) (checked a (s i) (stop i))) =
      (∑ i ∈ items, (replay i - monitored i)) -
        price * (∑ i ∈ items, (overhead a (s i) (stop i) : ℝ)) := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [checked_split, score, score, Nat.cast_add]
    ring
  constructor <;> intro h <;> linarith only [h,he]

/-- For a realized continuation past j, the first further checked update
is unavoidable. Later charges can be ignored for this sufficient test. -/
theorem stop_against (a : Shape) (s : ℕ) {j k : ℕ} (hjk : j < k)
    {price current later bound : ℝ} (hp : 0 ≤ price) (hdrop : current - later ≤ bound)
    (hprice : bound ≤ price * (increment a s j : ℝ)) :
    score price current (checked a s j) ≤ score price later (checked a s k) := by
  have hcost := checked_mono a s (show j+1 ≤ k from hjk)
  rw [checked_step] at hcost
  have hr : (checked a s j : ℝ) + increment a s j ≤ checked a s k := by
    exact_mod_cast hcost
  rw [← not_lt, benefit_iff]
  exact not_lt.mpr ((hdrop.trans hprice).trans
    (mul_le_mul_of_nonneg_left (by linarith only [hr]) hp))

/-- A common achievable-drop bound gives a simultaneous certificate.
This imposes no diminishing-returns hypothesis. -/
theorem stop_all (a : Shape) (s j : ℕ) (loss : ℕ → ℝ)
    {price bound : ℝ} (hp : 0 ≤ price)
    (hdrop : ∀ k > j, loss j - loss k ≤ bound)
    (hprice : bound ≤ price * (increment a s j : ℝ)) :
    ∀ k > j, score price (loss j) (checked a s j) ≤ score price (loss k) (checked a s k) :=
  fun k hk => stop_against a s hk hp (hdrop k hk) hprice

/-- For a unit-slope optimal scalar error on a ball, every possible
endpoint improvement up to N is bounded by r. The same bound does not
automatically apply to fitted losses or to log loss. -/
theorem stop_ball {X A : Type*} [Fintype X] [Nonempty X] [PseudoMetricSpace A]
    {p : ℕ → X → A} {N : ℕ} {r : ℝ} {c : A} (h : InBall p N c r)
    (a : Shape) (s j : ℕ) (q : X → ℝ) {price : ℝ} (hp : 0 ≤ price)
    (hprice : r ≤ price * (increment a s j : ℝ)) :
    ∀ k > j, k ≤ N →
      score price (Lip.error (p j) q 1) (checked a s j) ≤
      score price (Lip.error (p k) q 1) (checked a s k) := by
  intro k hjk hk
  apply stop_against a s hjk hp _ hprice
  exact (le_abs_self _).trans (((Path.cost_max _ _).2 (Set.mem_range_self q)).trans
    (cost_cap h (hjk.le.trans hk) hk))

end ShadeInfo.WorkPolicy
