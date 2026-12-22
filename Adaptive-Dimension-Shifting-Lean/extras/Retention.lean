import Std

/-!
# Gradient retention in singular coordinates
kineteq.ai research • Adaptive dimension shifting in language model training

Each pair stores a squared singular value and a weight on its right singular
direction. This file starts **after** reduction to these scalar coordinates.
It proves the budget-constrained maximum, a gap bound, and the efficiency test.
It does not construct a singular value decomposition or certify training traces.

The optimization is generic over linearly ordered fields using Lean's standard
library. The concrete threshold checks use exact rationals.
-/

namespace Kineteq.Retention

open Lean.Grind
attribute [local instance] Semiring.natCast

variable {R : Type} [Field R]

/-- Total weight allocated to the chosen directions. -/
def mass (xs : List (R × R)) : R := (xs.map Prod.snd).sum

/-- Squared energy captured in the scalar optimization. -/
def captured (xs : List (R × R)) : R := (xs.map fun p => p.1 * p.2).sum

/-- Each weight is in the unit interval. No independence assumption is used. -/
def InBox [LE R] (xs : List (R × R)) : Prop :=
  ∀ p ∈ xs, 0 ≤ p.2 ∧ p.2 ≤ 1

/-- An allocation preserves the specified spectrum and uses at most r units. -/
def Feasible [LE R] (s : List R) (r : Nat) (xs : List (R × R)) : Prop :=
  xs.map Prod.fst = s ∧ InBox xs ∧ mass xs ≤ (Nat.cast r : R)

/-- Put unit weight on the r leading directions and zero on the others. -/
def leading (s : List R) (r : Nat) : List (R × R) :=
  ((s.take r).map fun e => (e, 1)) ++ ((s.drop r).map fun e => (e, 0))

private theorem sum_append (xs ys : List R) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => rw [List.nil_append, List.sum_nil, Semiring.add_comm, Semiring.add_zero]
  | cons x xs ih => rw [List.cons_append, List.sum_cons, List.sum_cons, ih, Semiring.add_assoc]

theorem mass_append (xs ys : List (R × R)) :
    mass (xs ++ ys) = mass xs + mass ys := by
  simp only [mass, List.map_append, sum_append]

theorem captured_append (xs ys : List (R × R)) :
    captured (xs ++ ys) = captured xs + captured ys := by
  simp only [captured, List.map_append, sum_append]

private theorem constant_mass (s : List R) (w : R) :
    mass (s.map fun e => (e, w)) = (Nat.cast s.length : R) * w := by
  induction s with
  | nil => simp only [mass, List.map_nil, List.sum_nil, List.length_nil,
      Semiring.natCast_zero, Semiring.zero_mul]
  | cons x xs ih =>
    simp only [mass, List.map_cons, List.sum_cons, List.length_cons,
      Semiring.natCast_add, Semiring.natCast_one] at *
    rw [ih, Semiring.right_distrib, Semiring.one_mul, Semiring.add_comm]

private theorem constant_capture (s : List R) (w : R) :
    captured (s.map fun e => (e, w)) = s.sum * w := by
  induction s with
  | nil => simp only [captured, List.map_nil, List.sum_nil, Semiring.zero_mul]
  | cons x xs ih =>
    simp only [captured, List.map_cons, List.sum_cons] at *
    rw [ih, Semiring.right_distrib]

/-- The candidate actually attains the leading sum in the scalar problem. -/
theorem leading_captured (s : List R) (r : Nat) :
    captured (leading s r) = (s.take r).sum := by
  rw [leading, captured_append, constant_capture, constant_capture,
    Semiring.mul_one, Semiring.mul_zero, Semiring.add_zero]

variable [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

/-- The leading allocation respects both the box and the rank budget. -/
theorem leading_feasible {s : List R} {r : Nat} (hr : r ≤ s.length) :
    Feasible s r (leading s r) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [leading, List.map_map, Function.comp_def]
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp h
      exact ⟨OrderedRing.zero_le_one, Std.le_refl _⟩
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp h
      exact ⟨Std.le_refl _, OrderedRing.zero_le_one⟩
  · rw [leading, mass_append, constant_mass, constant_mass, List.length_take_of_le hr,
      Semiring.mul_one, Semiring.mul_zero, Semiring.add_zero]
    exact Std.le_refl _

/-- Missing weight in a block of large energies costs at least a per unit. -/
private theorem deficit (xs : List (R × R)) (a : R) (hb : InBox xs)
    (h : ∀ p ∈ xs, a ≤ p.1) :
    a * ((Nat.cast xs.length : R) - mass xs) ≤ (xs.map Prod.fst).sum - captured xs := by
  induction xs with
  | nil =>
    simp only [mass, captured, List.map_nil, List.sum_nil, List.length_nil,
      Semiring.natCast_zero]
    grind
  | cons p ps ih =>
    have h₁ := ih (fun q hq => hb q (List.mem_cons_of_mem _ hq))
      (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hp := (hb p (List.mem_cons_self ..)).2
    have h₂ := OrderedRing.mul_le_mul_of_nonneg_right (h p (List.mem_cons_self ..))
      (show 0 ≤ 1 - p.2 by grind)
    simp only [mass, captured, List.map_cons, List.sum_cons, List.length_cons,
      Semiring.natCast_add, Semiring.natCast_one] at h₁ ⊢
    grind

/-- Weight in a block of small energies contributes at most b per unit. -/
private theorem ceiling (xs : List (R × R)) (b : R) (hb : InBox xs)
    (h : ∀ p ∈ xs, p.1 ≤ b) : captured xs ≤ b * mass xs := by
  induction xs with
  | nil =>
    simp only [mass, captured, List.map_nil, List.sum_nil, Semiring.mul_zero]
    exact Std.le_refl _
  | cons p ps ih =>
    have h₁ := ih (fun q hq => hb q (List.mem_cons_of_mem _ hq))
      (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have h₂ := OrderedRing.mul_le_mul_of_nonneg_right (h p (List.mem_cons_self ..))
      (hb p (List.mem_cons_self ..)).1
    simp only [mass, captured, List.map_cons, List.sum_cons] at h₁ ⊢
    grind

/-- A spectral gap a − b charges for every unit missing from the leading block.
The head has as many entries as the full available weight budget. -/
theorem spectral_gap (hi lo : List (R × R)) (a b : R)
    (hb : InBox (hi ++ lo)) (hbudget : mass (hi ++ lo) ≤ (Nat.cast hi.length : R))
    (hhi : ∀ p ∈ hi, a ≤ p.1) (hlo : ∀ p ∈ lo, p.1 ≤ b) (hpos : 0 ≤ b) :
    (a - b) * ((Nat.cast hi.length : R) - mass hi) ≤
      (hi.map Prod.fst).sum - captured (hi ++ lo) := by
  have h₁ := deficit hi a (fun p hp => hb p (List.mem_append.mpr (.inl hp))) hhi
  have h₂ := ceiling lo b (fun p hp => hb p (List.mem_append.mpr (.inr hp))) hlo
  rw [mass_append] at hbudget
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left hbudget hpos
  rw [captured_append]
  grind

omit [LT R] [Std.LawfulOrderLT R] [OrderedRing R] in
/-- Sorted nonnegative energies have a nonnegative separator between blocks.
The empty tail uses separator zero. -/
private theorem separator (hi lo : List (R × R))
    (hpos : ∀ p ∈ hi ++ lo, 0 ≤ p.1)
    (hs : (hi ++ lo).Pairwise (fun p q => q.1 ≤ p.1)) :
    ∃ t : R, 0 ≤ t ∧ (∀ p ∈ hi, t ≤ p.1) ∧ (∀ p ∈ lo, p.1 ≤ t) := by
  obtain ⟨_, htail, hcross⟩ := List.pairwise_append.mp hs
  cases lo with
  | nil =>
    exact ⟨0, Std.le_refl _, fun p hp => hpos p (List.mem_append.mpr (.inl hp)),
      fun _ hq => False.elim (List.not_mem_nil hq)⟩
  | cons q qs =>
    refine ⟨q.1, hpos q (List.mem_append.mpr (.inr (List.mem_cons_self ..))),
      fun p hp => hcross p hp q (List.mem_cons_self ..), ?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hmem
    · exact Std.le_refl _
    · exact (List.pairwise_cons.mp htail).1 z hmem

/-- No feasible allocation beats the sum of the r largest squared singular values. -/
theorem top_r_bound {s : List R} {r : Nat} (hr : r ≤ s.length)
    (hs : s.Pairwise (fun a b => b ≤ a)) (hpos : ∀ e ∈ s, 0 ≤ e)
    {xs : List (R × R)} (h : Feasible s r xs) :
    captured xs ≤ (s.take r).sum := by
  obtain ⟨rfl, hb, hbudget⟩ := h
  rw [List.length_map] at hr
  have hpair := List.pairwise_map.mp hs
  have hnonneg : ∀ p ∈ xs, 0 ≤ p.1 :=
    fun p hp => hpos p.1 (List.mem_map_of_mem hp)
  let hi := xs.take r
  let lo := xs.drop r
  have heq : hi ++ lo = xs := List.take_append_drop _ _
  have hlen : hi.length = r := List.length_take_of_le hr
  obtain ⟨t, ht, hhi, hlo⟩ := separator hi lo (heq.symm ▸ hnonneg) (heq.symm ▸ hpair)
  have hgap := spectral_gap hi lo t t (by rw [heq]; exact hb)
    (by rw [heq, hlen]; exact hbudget) hhi hlo ht
  rw [heq] at hgap
  rw [← List.map_take]
  change captured xs ≤ (hi.map Prod.fst).sum
  grind

/-- Tail form for a residual whose energy plus the removed energy is the total.
This is the scalar optimization step used in a low-rank residual bound. -/
theorem tail_lower_bound {s : List R} {r : Nat} (hr : r ≤ s.length)
    (hs : s.Pairwise (fun a b => b ≤ a)) (hpos : ∀ e ∈ s, 0 ≤ e)
    {xs : List (R × R)} (h : Feasible s r xs)
    {residual : R} (hbalance : s.sum ≤ residual + captured xs) :
    (s.drop r).sum ≤ residual := by
  have hu := top_r_bound hr hs hpos h
  have htotal := sum_append (s.take r) (s.drop r)
  rw [List.take_append_drop] at htotal
  grind

private theorem div_mul {c : R} (hc : 0 < c) (x : R) : x / c * c = x := by
  rw [Field.div_eq_mul_inv, Semiring.mul_assoc, Field.inv_mul_cancel (by grind), Semiring.mul_one]

private theorem mul_cancel_le {a b c : R} (hc : 0 < c) (h : a * c ≤ b * c) :
    a ≤ b := by
  apply Std.not_lt.mp
  intro h'
  have := OrderedRing.mul_lt_mul_of_pos_right h' hc
  grind

private theorem div_mono {a b c : R} (h : a ≤ b) (hc : 0 < c) : a / c ≤ b / c := by
  apply mul_cancel_le hc
  rw [div_mul hc, div_mul hc]
  exact h

/-- The normalized bound is attained. In the application, left projection
can only shrink the captured energy, and aligned singular vectors attain it. -/
theorem optimal_retention {s : List R} {r : Nat} (hr : r ≤ s.length)
    (hs : s.Pairwise (fun a b => b ≤ a)) (hpos : ∀ e ∈ s, 0 ≤ e)
    (htotal : 0 < s.sum) :
    (∃ xs, Feasible s r xs ∧ captured xs / s.sum = (s.take r).sum / s.sum) ∧
    (∀ xs, Feasible s r xs → captured xs / s.sum ≤ (s.take r).sum / s.sum) := by
  exact ⟨⟨leading s r, leading_feasible hr, by rw [leading_captured]⟩,
    fun _ h => div_mono (top_r_bound hr hs hpos h) htotal⟩

/-- If a second projection contracts energy, it cannot improve the bound. -/
theorem two_sided_bound {s : List R} {r : Nat} (hr : r ≤ s.length)
    (hs : s.Pairwise (fun a b => b ≤ a)) (hpos : ∀ e ∈ s, 0 ≤ e)
    (htotal : 0 < s.sum) {xs : List (R × R)} (h : Feasible s r xs)
    {energy : R} (hcontract : energy ≤ captured xs) :
    energy / s.sum ≤ (s.take r).sum / s.sum := by
  exact div_mono (Std.le_trans hcontract (top_r_bound hr hs hpos h)) htotal

/-! ### First-order interpretation and aggregation across blocks -/

/-- Coordinates now pair the original gradient with the projected gradient. -/
def projectedEnergy (gp : List (R × R)) : R := (gp.map fun p => p.2 * p.2).sum

def directionalGain (gp : List (R × R)) : R := (gp.map fun p => p.1 * p.2).sum

def residualDot (gp : List (R × R)) : R := (gp.map fun p => (p.1 - p.2) * p.2).sum

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
/-- Orthogonality of the residual and the projected direction gives
⟨G, PG⟩ = ‖PG‖². This is the linear term in the loss decrease. -/
theorem orthogonal_gain (gp : List (R × R)) (horth : residualDot gp = 0) :
    directionalGain gp = projectedEnergy gp := by
  have h : directionalGain gp = projectedEnergy gp + residualDot gp := by
    clear horth
    induction gp with
    | nil =>
      simp only [directionalGain, projectedEnergy, residualDot, List.map_nil,
        List.sum_nil, Semiring.add_zero]
    | cons p ps ih =>
      simp only [directionalGain, projectedEnergy, residualDot, List.map_cons,
        List.sum_cons] at ih ⊢
      rw [ih]
      grind
  rw [h, horth, Semiring.add_zero]

/-- Per-block hypotheses accommodate distinct ranks and zero-energy blocks.
The denominator is required positive only after pooling. -/
theorem aggregate_bound {ι : Type} (blocks : List ι)
    (s : ι → List R) (r : ι → Nat) (xs : ι → List (R × R)) (energy : ι → R)
    (hr : ∀ i ∈ blocks, r i ≤ (s i).length)
    (hs : ∀ i ∈ blocks, (s i).Pairwise (fun a b => b ≤ a))
    (hpos : ∀ i ∈ blocks, ∀ e ∈ s i, 0 ≤ e)
    (h : ∀ i ∈ blocks, Feasible (s i) (r i) (xs i))
    (hc : ∀ i ∈ blocks, energy i ≤ captured (xs i))
    (ht : 0 < (blocks.map fun i => (s i).sum).sum) :
    (blocks.map energy).sum / (blocks.map fun i => (s i).sum).sum ≤
      (blocks.map fun i => ((s i).take (r i)).sum).sum /
        (blocks.map fun i => (s i).sum).sum := by
  apply div_mono _ ht
  have hu : ∀ i ∈ blocks, energy i ≤ ((s i).take (r i)).sum :=
    fun i hi => Std.le_trans (hc i hi)
      (top_r_bound (hr i hi) (hs i hi) (hpos i hi) (h i hi))
  clear hr hs hpos h hc ht
  induction blocks with
  | nil => exact Std.le_refl _
  | cons i is ih =>
    have h₁ := hu i (List.mem_cons_self ..)
    have h₂ := ih (fun j hj => hu j (List.mem_cons_of_mem _ hj))
    simp only [List.map_cons, List.sum_cons]
    grind

/-- At a fixed gradient, the ideal first-order gain per unit cost is
the arithmetic reduction times the retained fraction. -/
theorem efficiency_threshold {factor : R} (hf : 0 < factor) (target fraction : R) :
    target ≤ factor * fraction ↔ target / factor ≤ fraction := by
  constructor
  · intro h
    apply mul_cancel_le hf
    rw [div_mul hf, CommSemiring.mul_comm fraction]
    exact h
  · intro h
    have hh := OrderedRing.mul_le_mul_of_nonneg_right h (Std.le_of_lt hf)
    rw [div_mul hf, CommSemiring.mul_comm fraction] at hh
    exact hh

/-- A necessary condition for reaching a local target at a fixed gradient. -/
theorem necessary_retention {s : List R} {r : Nat} (hr : r ≤ s.length)
    (hs : s.Pairwise (fun a b => b ≤ a)) (hpos : ∀ e ∈ s, 0 ≤ e)
    (htotal : 0 < s.sum) {xs : List (R × R)} (h : Feasible s r xs)
    {energy : R} (hcontract : energy ≤ captured xs) {factor target : R} (hf : 0 < factor)
    (hgoal : target ≤ factor * (energy / s.sum)) :
    target / factor ≤ (s.take r).sum / s.sum :=
  Std.le_trans ((efficiency_threshold hf _ _).mp hgoal)
    (two_sided_bound hr hs hpos htotal h hcontract)

/-- Ideal 1024-fold arithmetic reduction requires at least 97.65625% retention
for 1000-fold local efficiency. This is not a statement about a training run. -/
theorem thousandfold_iff (fraction : Rat) :
    1000 ≤ 1024 * fraction ↔ 125 / 128 ≤ fraction := by
  rw [efficiency_threshold (by decide +kernel : (0 : Rat) < 1024)]
  rw [show (1000 : Rat) / 1024 = 125 / 128 by decide +kernel]

/-- The two rounded rank-16 fractions printed for update 1001 both miss that
local threshold. The empirical inputs themselves are not verified here. -/
theorem reported_update_1001 :
    (1024 : Rat) * (8159 / 10000) < 1000 ∧
    (1024 : Rat) * (1614 / 10000) < 1000 := by decide +kernel

end Kineteq.Retention
