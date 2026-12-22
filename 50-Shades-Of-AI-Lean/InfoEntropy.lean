import Shading
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shannon entropy of deterministic readings

All logarithms use base e. The source is finite. The label spaces need
not be finite unless using a grouped expression. Zero-weight source
points have no effect. The chain rule and the refinement inequalities
hold for nonnegative weights even without normalization.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.Entropy

open Finset
open scoped Classical
variable {X A B : Type*} [Fintype X]

/-- Weight of the fiber over a label. -/
def mass (w : X → ℝ) (p : X → A) (a : A) : ℝ :=
  ∑ x, if p x = a then w x else 0

/-- Shannon entropy in nats for probability weights. -/
def H (w : X → ℝ) (p : X → A) : ℝ :=
  ∑ x, -(w x) * Real.log (mass w p (p x))

/-- Conditional entropy of the first reading given the second. -/
def cond (w : X → ℝ) (q : X → B) (p : X → A) : ℝ :=
  ∑ x, -(w x) * Real.log (mass w (fun t => (p t, q t)) (p x, q x) / mass w p (p x))

/-- Only pairs of positive-weight points have to be distinguished. -/
def RefinesOnSupport (w : X → ℝ) (p : X → A) (q : X → B) : Prop :=
  ∀ x y, 0 < w x → 0 < w y → p x = p y → q x = q y

variable {w : X → ℝ} {p : X → A} {q : X → B}

omit [Fintype X] in
theorem refines_support (hpq : Shading.Refines p q) (w : X → ℝ) :
    RefinesOnSupport w p q :=
  fun x y _ _ => hpq x y

omit [Fintype X] in
theorem refines_iff_full (hw : ∀ x, 0 < w x) :
    RefinesOnSupport w p q ↔ Shading.Refines p q :=
  ⟨fun h x y => h x y (hw x) (hw y), fun h => refines_support h w⟩

theorem mass_nonneg (hw : ∀ x, 0 ≤ w x) (p : X → A) (a : A) :
    0 ≤ mass w p a :=
  sum_nonneg fun x _ => by split <;> first | exact hw x | exact le_rfl

theorem mass_pos (hw : ∀ x, 0 ≤ w x) (p : X → A) {x : X} (hx : 0 < w x) :
    0 < mass w p (p x) := by
  unfold mass
  apply sum_pos' (fun y _ => by split <;> first | exact hw y | exact le_rfl)
  exact ⟨x, mem_univ x, by simpa⟩

theorem mass_le_one (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1) (p : X → A) (a : A) :
    mass w p a ≤ 1 := by
  rw [← h1]
  apply sum_le_sum
  intro x _
  split <;> first | exact le_rfl | exact hw x

theorem H_nonneg (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1) (p : X → A) :
    0 ≤ H w p :=
  sum_nonneg fun x _ => mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hw x))
    (Real.log_nonpos (mass_nonneg hw p (p x)) (mass_le_one hw h1 p (p x)))

theorem sum_grouped [Fintype A] (w : X → ℝ) (p : X → A) (L : A → ℝ) :
    (∑ x, -(w x) * L (p x)) = ∑ a, -(mass w p a) * L a := by
  simp only [mass, ← sum_neg_distrib, sum_mul]
  rw [sum_comm (s := univ (α := A))]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single_of_mem (p x) (mem_univ _)]
  · simp
  · intro a _ h
    simp [Ne.symm h]

theorem H_grouped [Fintype A] (w : X → ℝ) (p : X → A) :
    H w p = ∑ a, -(mass w p a) * Real.log (mass w p a) :=
  sum_grouped w p (fun a => Real.log (mass w p a))

theorem cond_grouped [Fintype A] [Fintype B] (w : X → ℝ) (q : X → B) (p : X → A) :
    cond w q p = ∑ a : A, ∑ b : B, -(mass w (fun x => (p x, q x)) (a,b)) *
      Real.log (mass w (fun x => (p x, q x)) (a,b) / mass w p a) := by
  let pair := fun x => (p x, q x)
  have h := sum_grouped w pair (fun t => Real.log (mass w pair t / mass w p t.1))
  rw [Fintype.sum_prod_type] at h
  exact h

theorem chain_rule (hw : ∀ x, 0 ≤ w x) (p : X → A) (q : X → B) :
    H w (fun x => (p x, q x)) = H w p + cond w q p := by
  unfold H cond
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rcases (hw x).eq_or_lt with hz | hx
  · simp [← hz]
  rw [Real.log_div (mass_pos hw (fun y => (p y, q y)) hx).ne' (mass_pos hw p hx).ne']
  ring

omit [Fintype X] in
private theorem weight_le (hw : ∀ x, 0 ≤ w x) (hpq : RefinesOnSupport w p q)
    {x : X} (hx : 0 < w x) (y : X) :
    (if p y = p x then w y else 0) ≤ (if q y = q x then w y else 0) := by
  by_cases he : p y = p x
  · rcases (hw y).eq_or_lt with hz | hy
    · simp [← hz]
    · rw [if_pos he, if_pos (hpq y x hy hx he)]
  · rw [if_neg he]
    split <;> first | exact hw y | exact le_rfl

theorem mass_mono (hw : ∀ x, 0 ≤ w x) (hpq : RefinesOnSupport w p q)
    {x : X} (hx : 0 < w x) : mass w p (p x) ≤ mass w q (q x) :=
  sum_le_sum fun y _ => weight_le hw hpq hx y

theorem mass_strict (hw : ∀ x, 0 ≤ w x) (hpq : RefinesOnSupport w p q)
    {x y : X} (hx : 0 < w x) (hy : 0 < w y)
    (he : q x = q y) (hne : p x ≠ p y) :
    mass w p (p x) < mass w q (q x) := by
  apply sum_lt_sum (fun z _ => weight_le hw hpq hx z)
  refine ⟨y, mem_univ y, ?_⟩
  rwa [if_neg (Ne.symm hne), if_pos he.symm]

private theorem entropy_term_le (hw : ∀ x, 0 ≤ w x) (hpq : RefinesOnSupport w p q)
    (x : X) :
    -(w x) * Real.log (mass w q (q x)) ≤ -(w x) * Real.log (mass w p (p x)) := by
  rcases (hw x).eq_or_lt with hz | hx
  · simp [← hz]
  exact mul_le_mul_of_nonpos_left
    (Real.log_le_log (mass_pos hw p hx) (mass_mono hw hpq hx)) (neg_nonpos.mpr hx.le)

theorem H_mono_support (hw : ∀ x, 0 ≤ w x) (hpq : RefinesOnSupport w p q) :
    H w q ≤ H w p :=
  sum_le_sum fun x _ => entropy_term_le hw hpq x

theorem H_mono (hw : ∀ x, 0 ≤ w x) (hpq : Shading.Refines p q) :
    H w q ≤ H w p :=
  H_mono_support hw (refines_support hpq w)

theorem H_strict (hw : ∀ x, 0 ≤ w x) (hpq : RefinesOnSupport w p q)
    {x y : X} (hx : 0 < w x) (hy : 0 < w y)
    (he : q x = q y) (hne : p x ≠ p y) :
    H w q < H w p := by
  apply sum_lt_sum (fun z _ => entropy_term_le hw hpq z)
  exact ⟨x, mem_univ x, mul_lt_mul_of_neg_left
    (Real.log_lt_log (mass_pos hw p hx) (mass_strict hw hpq hx hy he hne)) (neg_neg_of_pos hx)⟩

theorem H_eq_iff_support (hw : ∀ x, 0 ≤ w x) (hpq : RefinesOnSupport w p q) :
    H w p = H w q ↔ RefinesOnSupport w q p := by
  constructor
  · intro h x y hx hy he
    by_contra hne
    exact (H_strict hw hpq hx hy he hne).ne h.symm
  · exact fun h => le_antisymm (H_mono_support hw h) (H_mono_support hw hpq)

theorem H_eq_iff (hw : ∀ x, 0 ≤ w x) (hpq : Shading.Refines p q) :
    H w p = H w q ↔ RefinesOnSupport w q p :=
  H_eq_iff_support hw (refines_support hpq w)

theorem H_eq_iff_full (hw : ∀ x, 0 < w x) (hpq : Shading.Refines p q) :
    H w p = H w q ↔ Shading.Refines q p :=
  (H_eq_iff (fun x => (hw x).le) hpq).trans (refines_iff_full hw)

theorem cond_nonneg (hw : ∀ x, 0 ≤ w x) (q : X → B) (p : X → A) :
    0 ≤ cond w q p := by
  have h : Shading.Refines (fun x => (p x, q x)) p := fun _ _ h => congrArg Prod.fst h
  have hh := H_mono hw h
  rw [chain_rule hw] at hh
  exact (le_add_iff_nonneg_right _).mp hh

theorem cond_zero_iff (hw : ∀ x, 0 ≤ w x) :
    cond w q p = 0 ↔ RefinesOnSupport w p q := by
  have h : Shading.Refines (fun x => (p x, q x)) p := fun _ _ h => congrArg Prod.fst h
  have hh := H_eq_iff hw h
  rw [chain_rule hw, add_eq_left] at hh
  refine hh.trans ⟨fun hh x y hx hy he => congrArg Prod.snd (hh x y hx hy he), ?_⟩
  exact fun h x y hx hy he => Prod.ext he (h x y hx hy he)

theorem cond_zero_iff_full (hw : ∀ x, 0 < w x) :
    cond w q p = 0 ↔ Shading.Refines p q :=
  (cond_zero_iff (fun x => (hw x).le)).trans (refines_iff_full hw)

theorem refinement_chain (hw : ∀ x, 0 ≤ w x) (hpq : RefinesOnSupport w p q) :
    H w p = H w q + cond w p q := by
  rw [← chain_rule hw]
  exact ((H_eq_iff hw (p := fun x => (q x, p x)) (q := p)
    (fun _ _ h => congrArg Prod.snd h)).mpr
    (fun x y hx hy he => Prod.ext (hpq x y hx hy he) he)).symm

theorem conditional_balance (hw : ∀ x, 0 ≤ w x) (p : X → A) (q : X → B) :
    H w p + cond w q p = H w q + cond w p q := by
  rw [← chain_rule hw, ← chain_rule hw]
  exact (H_eq_iff hw (p := fun x => (p x, q x)) (q := fun x => (q x, p x))
    (fun _ _ h => congrArg Prod.swap h)).mpr (fun _ _ _ _ h => congrArg Prod.swap h)

/-! ## A sharp threshold at a given atom floor -/

/-- Weights of two different labels inside one fiber cannot exceed
the weight of that fiber. -/
theorem split_mass (hw : ∀ x, 0 ≤ w x) (p : X → A) (q : X → B)
    {a : A} {b c : B} (hne : b ≠ c) :
    mass w (fun t => (p t, q t)) (a,b) + mass w (fun t => (p t, q t)) (a,c) ≤
      mass w p a := by
  unfold mass
  rw [← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  by_cases ha : p z = a
  · by_cases hb : q z = b
    · simp [ha, hb, hne]
    · by_cases hc : q z = c
      · simp [ha, hc, hne.symm]
      · simpa [ha, hb, hc] using hw z
  · simp [ha]

/-- Two disjoint positive cells incur at least two log 2 in the
sum of the unweighted negative log conditional probabilities. -/
theorem split_log {a b M : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : a + b ≤ M) :
    2 * Real.log 2 ≤ (Real.log M - Real.log a) + (Real.log M - Real.log b) := by
  have hm : 0 < M := lt_of_lt_of_le (add_pos ha hb) hs
  have h2 : (0:ℝ) < 2 := by norm_num
  have hs2 : (2:ℝ)^2 * (a*b) ≤ M^2 := by
    nlinarith only [sq_nonneg (a-b), mul_nonneg (sub_nonneg.mpr hs)
      (add_pos hm (add_pos ha hb)).le]
  have hh := Real.log_le_log (mul_pos (pow_pos h2 2) (mul_pos ha hb)) hs2
  rw [Real.log_mul (pow_pos h2 2).ne' (mul_pos ha hb).ne', Real.log_mul ha.ne' hb.ne',
    Real.log_pow, Real.log_pow] at hh
  push_cast at hh
  linarith

theorem cond_diff (hw : ∀ x, 0 ≤ w x) (q : X → B) (p : X → A) :
    cond w q p = ∑ x, w x * (Real.log (mass w p (p x)) -
      Real.log (mass w (fun t => (p t, q t)) (p x, q x))) := by
  refine sum_congr rfl fun x _ => ?_
  rcases (hw x).eq_or_lt with hz | hx
  · simp [← hz]
  rw [Real.log_div (mass_pos hw (fun y => (p y, q y)) hx).ne' (mass_pos hw p hx).ne']
  ring

/-- Two positive source atoms of individual weight at least m,
sharing the reading p but distinguished by q, force a definite
lower bound on conditional entropy. No global mass floor is needed. -/
theorem split_forces_entropy (hw : ∀ x, 0 ≤ w x) {m : ℝ} (hm : 0 < m)
    {x y : X} (hx : m ≤ w x) (hy : m ≤ w y) (he : p x = p y) (hne : q x ≠ q y) :
    2 * m * Real.log 2 ≤ cond w q p := by
  let r := fun z => (p z,q z)
  let L := fun z => Real.log (mass w p (p z)) - Real.log (mass w r (r z))
  have hL (z : X) (hz : 0 < w z) : 0 ≤ L z :=
    sub_nonneg.mpr (Real.log_le_log (mass_pos hw r hz)
      (mass_mono hw (p := r) (q := p) (fun _ _ _ _ h => congrArg Prod.fst h) hz))
  have hs := split_mass hw p q (a := p x) hne
  have hxy : 2 * Real.log 2 ≤ L x + L y := by
    dsimp [L,r]
    rw [← he]
    have hmy := mass_pos hw r (hm.trans_le hy)
    dsimp [r] at hmy
    rw [← he] at hmy
    exact split_log (mass_pos hw r (hm.trans_le hx)) hmy hs
  have hrest (z : X) : 0 ≤ w z * L z := by
    rcases (hw z).eq_or_lt with hz | hz
    · rw [← hz, zero_mul]
    exact mul_nonneg hz.le (hL z hz)
  rw [cond_diff hw]
  calc
    2 * m * Real.log 2 = m * (2 * Real.log 2) := by ring
    _ ≤ m * (L x + L y) := mul_le_mul_of_nonneg_left hxy hm.le
    _ ≤ w x * L x + w y * L y := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right hx (hL x (hm.trans_le hx)))
        (mul_le_mul_of_nonneg_right hy (hL y (hm.trans_le hy)))
    _ = ∑ z ∈ ({x,y} : Finset X), w z * L z := (sum_pair (f := fun z => w z * L z) (ne_of_apply_ne q hne)).symm
    _ ≤ ∑ z, w z * L z :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => hrest z)

/-- Below the threshold there is an exact deterministic translation
on all atoms whose weights meet the specified floor. -/
theorem heavy_refinement {m : ℝ} (hw : ∀ x, 0 ≤ w x) (hm : 0 < m)
    (h : cond w q p < 2 * m * Real.log 2) :
    ∀ x y, m ≤ w x → m ≤ w y → p x = p y → q x = q y := by
  intro x y hx hy he
  by_contra hne
  exact (not_le_of_gt h) (split_forces_entropy hw hm hx hy he hne)

theorem cond_lt_iff_refines {m : ℝ} (hm : 0 < m) (hw : ∀ x, m ≤ w x) :
    cond w q p < 2 * m * Real.log 2 ↔ Shading.Refines p q := by
  have hp (x : X) := hm.trans_le (hw x)
  constructor
  · exact fun h x y => heavy_refinement (fun z => (hp z).le) hm h x y (hw x) (hw y)
  · intro href
    rw [(cond_zero_iff_full hp).mpr href]
    exact mul_pos (mul_pos (by norm_num) hm) (Real.log_pos (by norm_num))

/-- The constant 2 log 2 is attained by two equally weighted atoms.
The normalized choice is m = 1/2. -/
theorem two_atom_equality (m : ℝ) (hm : 0 < m) :
    cond (fun _ : Bool => m) id (fun _ => ()) = 2 * m * Real.log 2 := by
  rw [cond_diff (fun _ => hm.le)]
  simp [mass, Fintype.sum_bool, ← two_mul, Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hm.ne']
  ring

end ShadeInfo.Entropy
