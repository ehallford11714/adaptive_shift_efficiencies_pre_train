import InfoGrid
import InfoBinary

/-!
# The minimum partition for a finite grid of scalar tasks

We count distinct output labels of a reading. Zero scaled distance is observable
even on a two-level grid. With slack η any identification must lie in a connected
component of the closed 2η-sublevel graph, provided the grid spans more than 2η.
The component restriction is necessary. We make no general sufficiency claim.
-/
set_option autoImplicit false
noncomputable section
namespace ShadeInfo.PartExact

open Lip Finset Relation
open scoped Classical

variable {X A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    {K L Δ η : ℝ} {m : ℕ} {p : X → A} {r : X → B}

/-- The row of scaled distances from x, regarded as a point in the sup norm. -/
def row (p : X → A) (K : ℝ) (x y : X) := K * dist (p x) (p y)

/-- Number of distinct labels used by f, equivalently the number of its fibers. -/
def count {Y : Type*} [Fintype X] (f : X → Y) : ℕ := (univ.image f).card

/-- Closed sublevel edges. The equality case at the threshold matters. -/
def Chain (p : X → A) (K t : ℝ) : X → X → Prop :=
  ReflTransGen (fun x y => K * dist (p x) (p y) ≤ t)

variable [Fintype X]

theorem row_dist (p : X → A) (hK : 0 ≤ K) (x y : X) :
    dist (row p K x) (row p K y) = K * dist (p x) (p y) := by
  apply le_antisymm
  · refine (dist_pi_le_iff (mul_nonneg hK dist_nonneg)).mpr ?_
    intro z
    rw [Real.dist_eq, row, row, ← mul_sub, abs_mul, abs_of_nonneg hK]
    exact mul_le_mul_of_nonneg_left (abs_dist_sub_le (p x) (p y) (p z)) hK
  · have h := dist_le_pi_dist (row p K x) (row p K y) y
    rw [Real.dist_eq, row, row, dist_self, mul_zero, sub_zero,
      abs_of_nonneg (mul_nonneg hK dist_nonneg)] at h
    exact h

theorem row_eq_iff (p : X → A) (hK : 0 ≤ K) (x y : X) :
    row p K x = row p K y ↔ K * dist (p x) (p y) = 0 := by
  rw [← dist_eq_zero, row_dist p hK]

variable [Nonempty X]

/-- One-sided allowance for error increases under a new reading r. -/
def Excess (p : X → A) (K : ℝ) (r : X → B) (L Δ : ℝ) (m : ℕ) (η : ℝ) : Prop :=
  ∀ b : X → ℕ, (∀ x, b x ≤ m) → error r (level Δ b) L ≤ error p (level Δ b) K + η

def ExactGrid (p : X → A) (K : ℝ) (r : X → B) (L Δ : ℝ) (m : ℕ) : Prop :=
  ∀ b : X → ℕ, (∀ x, b x ≤ m) → error r (level Δ b) L = error p (level Δ b) K

theorem count_le {Y Z : Type*} (f : X → Y) (g : X → Z)
    (h : ∀ x y, g x = g y → f x = f y) : count f ≤ count g := by
  let k : Z → Y := fun z => f (Function.invFun g z)
  unfold count
  refine le_trans (b := ((univ.image g).image k).card) (card_le_card ?_) card_image_le
  intro u hu
  obtain ⟨x, _, rfl⟩ := mem_image.mp hu
  exact mem_image.mpr ⟨g x, mem_image_of_mem g (mem_univ _),
    h _ _ (Function.invFun_eq ⟨x, rfl⟩)⟩

omit [Fintype X] [Nonempty X] in
theorem binary_grid {q : X → ℝ} (hq : Binary (Δ * m) q) :
    ∃ b : X → ℕ, (∀ x, b x ≤ m) ∧ level Δ b = q := by
  refine ⟨fun x => if q x = 0 then 0 else m, ?_, ?_⟩
  · intro x
    by_cases h : q x = 0 <;> simp [h]
  · funext x
    by_cases hx : q x = 0
    · simp [level, hx]
    · simp only [level, if_neg hx]
      exact ((hq x).resolve_left hx).symm

/-- All grid tasks include the binary cuts at the two endpoints. -/
theorem singlelink_bound (hL : 0 ≤ L) (he : Excess p K r L Δ m η) (x y : X) :
    singleLink p K (Δ * m) x y ≤ L * dist (r x) (r y) + 2 * η := by
  obtain ⟨q, hq, hv⟩ := (binary_reconstruct p K (Δ * m) x y).1
  obtain ⟨b, hb, rfl⟩ := binary_grid (show Binary (Δ * m) q from hq)
  rw [← hv]
  dsimp only
  linarith only [pair_le r (level Δ b) hL x y, he b hb]

/-- A merge at small slack forces a chain of edges of length at most 2η.
Finiteness permits passing from open to closed sublevel sets. -/
theorem merge_component (hK : 0 ≤ K) (hL : 0 ≤ L) (hη : 0 ≤ η)
    (hcap : 2 * η < Δ * m) (he : Excess p K r L Δ m η) (x y : X)
    (hxy : L * dist (r x) (r y) = 0) : Chain p K (2 * η) x y := by
  by_cases hd : K * dist (p x) (p y) ≤ 2 * η
  · exact ReflTransGen.single hd
  let d : X × X → ℝ := fun e => K * dist (p e.1) (p e.2)
  let S := univ.filter (fun e => 2 * η < d e)
  have hS : S.Nonempty := ⟨(x, y), mem_filter.mpr ⟨mem_univ _, lt_of_not_ge hd⟩⟩
  obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image S d hS
  have ht : 2 * η < min (Δ * m) (d u) := lt_min hcap (mem_filter.mp hu).2
  have hs := singlelink_bound hL he x y
  rw [hxy, zero_add] at hs
  have hc := (singleLink_lt_iff p hK (lt_of_le_of_lt (by linarith) ht)
    (min_le_left _ _) x y).mp (hs.trans_lt ht)
  clear hs hd hxy
  induction hc with
  | refl => exact ReflTransGen.refl
  | @tail a b _ hab ih =>
    apply ReflTransGen.tail ih
    by_contra! h
    exact (not_le.mpr hab) ((min_le_right _ _).trans
      (hmin (a, b) (mem_filter.mpr ⟨mem_univ _, h⟩)))

/-- A positive merge requires the capped minimum positive separation to be ≤ 2η.
This witness formulation also works on spaces with no positive separations. -/
theorem merge_separation (hK : 0 ≤ K) (hL : 0 ≤ L) (hη : 0 ≤ η)
    (he : Excess p K r L Δ m η) (x y : X) (hpos : 0 < K * dist (p x) (p y))
    (hxy : L * dist (r x) (r y) = 0) :
    ∃ i j, 0 < K * dist (p i) (p j) ∧ min (Δ * m) (K * dist (p i) (p j)) ≤ 2 * η := by
  by_cases hc : Δ * m ≤ 2 * η
  · exact ⟨x, y, hpos, (min_le_left _ _).trans hc⟩
  have hchain := merge_component hK hL hη (lt_of_not_ge hc) he x y hxy
  by_contra! h
  have heq : row p K x = row p K y := by
    clear hxy hpos
    induction hchain with
    | refl => rfl
    | @tail a b _ hab ih =>
      refine ih.trans ((row_eq_iff p hK a b).mpr ?_)
      refine le_antisymm (le_of_not_gt ?_) (mul_nonneg hK dist_nonneg)
      intro hpos
      exact (not_lt.mpr ((min_le_right _ _).trans hab)) (h a b hpos)
  exact hpos.ne' ((row_eq_iff p hK x y).mp heq)

/-- If all positive capped distances exceed 2η, no such pair can be merged. -/
theorem protected_rows (hK : 0 ≤ K) (hL : 0 ≤ L) (hη : 0 ≤ η)
    (he : Excess p K r L Δ m η)
    (hgap : ∀ i j, 0 < K * dist (p i) (p j) →
      2 * η < min (Δ * m) (K * dist (p i) (p j))) (x y : X)
    (hxy : L * dist (r x) (r y) = 0) : row p K x = row p K y := by
  apply (row_eq_iff p hK x y).mpr
  refine le_antisymm (le_of_not_gt ?_) (mul_nonneg hK dist_nonneg)
  intro hpos
  obtain ⟨i, j, hij, hle⟩ := merge_separation hK hL hη he x y hpos hxy
  exact (not_lt.mpr hle) (hgap i j hij)

/-- At zero slack even one-sided domination prevents positive merges. -/
theorem no_positive_merge (hK : 0 ≤ K) (hL : 0 ≤ L) (hcap : 0 < Δ * m)
    (he : Excess p K r L Δ m 0) (x y : X)
    (hxy : L * dist (r x) (r y) = 0) : K * dist (p x) (p y) = 0 := by
  apply (row_eq_iff p hK x y).mp
  apply protected_rows hK hL le_rfl he _ x y hxy
  intro i j hij
  rw [mul_zero]
  exact lt_min hcap hij

theorem exact_zero_iff (hK : 0 ≤ K) (hL : 0 ≤ L) (hcap : 0 < Δ * m)
    (he : ExactGrid p K r L Δ m) (x y : X) :
    K * dist (p x) (p y) = 0 ↔ L * dist (r x) (r y) = 0 := by
  constructor
  · apply no_positive_merge hL hK hcap _ x y
    intro b hb
    rw [he b hb, add_zero]
  · apply no_positive_merge hK hL hcap _ x y
    intro b hb
    rw [he b hb, add_zero]

theorem exact_zero_count (hK : 0 ≤ K) (hL : 0 ≤ L) (hcap : 0 < Δ * m)
    (he : ExactGrid p K r L Δ m) : count (row p K) = count (row r L) := by
  have hf (x y : X) : row p K x = row p K y ↔ row r L x = row r L y := by
    rw [row_eq_iff p hK, row_eq_iff r hL, exact_zero_iff hK hL hcap he]
  exact le_antisymm (count_le _ _ fun x y => (hf x y).mpr)
    (count_le _ _ fun x y => (hf x y).mp)

/-- Lower bound for the number of labels, in any pseudometric codomain. -/
theorem exact_min_labels (hK : 0 ≤ K) (hL : 0 ≤ L) (hcap : 0 < Δ * m)
    (he : ExactGrid p K r L Δ m) : count (row p K) ≤ count r := by
  rw [exact_zero_count hK hL hcap he]
  apply count_le
  intro x y hxy
  rw [row_eq_iff r hL, hxy, dist_self, mul_zero]

/-- The row reading attains the lower bound and preserves even unrestricted tasks. -/
theorem row_all_tasks (p : X → A) (hK : 0 ≤ K) (q : X → ℝ) :
    error (row p K) q 1 = error p q K := by
  apply (profile_eq_iff (row p K) p zero_le_one hK).mpr _ q
  intro x y
  rw [one_mul, row_dist p hK]

theorem exact_minimum (p : X → A) (hK : 0 ≤ K) (hcap : 0 < Δ * m) :
    IsLeast {n : ℕ | ∃ f : X → X → ℝ, ExactGrid p K f 1 Δ m ∧ count f = n}
      (count (row p K)) := by
  refine ⟨⟨row p K, fun b _ => row_all_tasks p hK (level Δ b), rfl⟩, ?_⟩
  rintro n ⟨f, he, rfl⟩
  exact exact_min_labels hK zero_le_one hcap he

end ShadeInfo.PartExact
