import InfoEntropy
import InfoRisk
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A sharp entropy bound for squared loss

Two conditionally independent draws given the same reading represent
both conditional variance and conditional entropy as weighted pair sums.
With natural logarithms the sharp constant is 4 log 2. All finite source
weights can be nonnegative and their sum need not be one.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.RiskEntropy
open Finset Risk
open scoped Classical

/-- The value at s = 1 is irrelevant because the pair weight is then zero. -/
def coeff (s : ℝ) : ℝ := -Real.log s / (1-s)

theorem coeff_series {s : ℝ} (hs : 0 < s) (hu : s < 1) :
    HasSum (fun n : ℕ => (1-s)^n / ((n:ℝ)+1)) (coeff s) := by
  have h : |1-s| < 1 := by rw [abs_of_pos (by linarith : 0 < 1-s)]; linarith
  have hh := (Real.hasSum_pow_div_log_of_abs_lt_one h).div_const (1-s)
  rw [sub_sub_cancel] at hh
  have he : (fun n : ℕ => (1-s)^(n+1) / ((n:ℝ)+1) / (1-s)) =
      (fun n : ℕ => (1-s)^n / ((n:ℝ)+1)) := by
    funext n
    rw [pow_succ, div_right_comm, mul_div_cancel_right₀ _ (by linarith : 1-s ≠ 0)]
  rw [he] at hh
  exact hh

private theorem power_pair {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 1 ≤ a+b) (n : ℕ) : 2 * (1/2 : ℝ)^n ≤ a^n + b^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h : 0 ≤ (a^n - b^n)*(a-b) := by
      rcases le_total a b with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ ha h n))
          (sub_nonpos.mpr h)
      · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hb h n)) (sub_nonneg.mpr h)
    rw [pow_succ, pow_succ, pow_succ]
    have h' := mul_le_mul_of_nonneg_left hab (add_nonneg (pow_nonneg ha n) (pow_nonneg hb n))
    linarith

theorem coeff_pair {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s+t ≤ 1) :
    4 * Real.log 2 ≤ coeff s + coeff t := by
  have h := (coeff_series (show (0:ℝ)<1/2 by norm_num) (by norm_num)).mul_left 2
  have he : 2 * coeff (1/2) = 4 * Real.log 2 := by
    rw [coeff, one_div, Real.log_inv]
    ring
  rw [he] at h
  refine hasSum_le ?_ h ((coeff_series hs (by linarith)).add (coeff_series ht (by linarith)))
  intro n
  dsimp only
  rw [div_add_div_same, ← mul_div_assoc, show (1:ℝ)-1/2 = 1/2 by norm_num]
  exact div_le_div_of_nonneg_right
    (power_pair (by linarith) (by linarith) (by linarith) n) (by positivity)

variable {X A : Type*} [Fintype X]

def pair (w : X → ℝ) (p : X → A) (x y : X) : ℝ :=
  (w x / Entropy.mass w p (p x)) * (if p y = p x then w y else 0)

def posterior (w : X → ℝ) (p : X → A) (q : X → ℝ) (x : X) : ℝ :=
  Entropy.mass w (fun t => (p t,q t)) (p x,q x) / Entropy.mass w p (p x)

def off (w : X → ℝ) (p : X → A) (q : X → ℝ) (x y : X) : ℝ :=
  if q y = q x then 0 else pair w p x y

variable {w : X → ℝ}

theorem pair_symm (w : X → ℝ) (p : X → A) (x y : X) :
    pair w p x y = pair w p y x := by
  unfold pair
  by_cases h : p y = p x
  · rw [h, if_pos rfl, if_pos rfl]
    ring
  · rw [if_neg h, if_neg (Ne.symm h), mul_zero, mul_zero]

theorem pair_sum (hw : ∀ x, 0 ≤ w x) (p : X → A) (x : X) :
    ∑ y, pair w p x y = w x := by
  unfold pair
  rw [← mul_sum]
  change w x / Entropy.mass w p (p x) * Entropy.mass w p (p x) = w x
  rcases (hw x).eq_or_lt with h | h
  · rw [← h, zero_div, zero_mul]
  · exact div_mul_cancel₀ _ (Entropy.mass_pos hw p h).ne'

theorem pair_residual (hw : ∀ x, 0 ≤ w x) (p : X → A) (q : X → ℝ) (x : X) :
    ∑ y, pair w p x y * (q y - estimate w p q y) = 0 := by
  have h := mean_residual hw p q (p x)
  rw [fiber, sum_filter] at h
  calc
    _ = (w x / Entropy.mass w p (p x)) *
        ∑ y, if p y = p x then w y * (q y - mean w p q (p x)) else 0 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      by_cases hy : p y = p x
      · simp only [pair, estimate, hy, if_true, mul_assoc]
      · simp only [pair, if_neg hy, mul_zero, zero_mul]
    _ = 0 := by rw [h, mul_zero]

theorem pair_variance (hw : ∀ x, 0 ≤ w x) (p : X → A) (q : X → ℝ) :
    ∑ x, ∑ y, pair w p x y * (q x - q y)^2 = 2 * irreducible w p q := by
  let u := fun x => q x - estimate w p q x
  have hfirst : ∑ x, ∑ y, pair w p x y * u x ^ 2 = irreducible w p q := by
    simp_rw [← sum_mul, pair_sum hw]
    rfl
  have hsecond : ∑ x, ∑ y, pair w p x y * u y ^ 2 = irreducible w p q := by
    rw [← hfirst, sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [pair_symm]
  have hcross : ∑ x, ∑ y, pair w p x y * u y * u x = 0 := by
    apply sum_eq_zero
    intro x _
    rw [← sum_mul, show ∑ y, pair w p x y * u y = 0 from pair_residual hw p q x, zero_mul]
  calc
    _ = (∑ x, ∑ y, pair w p x y * u x ^ 2) + (∑ x, ∑ y, pair w p x y * u y ^ 2)
        - 2 * (∑ x, ∑ y, pair w p x y * u y * u x) := by
      rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      apply sum_congr rfl
      intro x _
      rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      apply sum_congr rfl
      intro y _
      by_cases h : p y = p x
      · dsimp only [u, estimate]
        rw [h]
        ring
      · simp [pair,h]
    _ = _ := by rw [hfirst, hsecond, hcross]; ring


theorem off_sum (hw : ∀ x, 0 ≤ w x) (p : X → A) (q : X → ℝ) (x : X) :
    ∑ y, off w p q x y = w x * (1 - posterior w p q x) := by
  have h : ∑ y, (pair w p x y - off w p q x y) =
      (w x / Entropy.mass w p (p x)) * Entropy.mass w (fun t => (p t,q t)) (p x,q x) := by
    conv_rhs => arg 2; unfold Entropy.mass
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    by_cases hq : q y = q x <;> by_cases hp : p y = p x <;> simp [off,pair,hp,hq]
  rw [sum_sub_distrib, pair_sum hw] at h
  rw [posterior]
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

theorem pair_entropy (hw : ∀ x, 0 ≤ w x) (p : X → A) (q : X → ℝ) :
    ∑ x, ∑ y, (off w p q x y * coeff (posterior w p q x) +
       off w p q y x * coeff (posterior w p q y)) = 2 * Entropy.cond w q p := by
  have h : ∑ x, ∑ y, off w p q x y * coeff (posterior w p q x) = Entropy.cond w q p := by
    apply sum_congr rfl
    intro x _
    rw [← sum_mul, off_sum hw]
    change w x * (1 - posterior w p q x) * coeff (posterior w p q x)
      = -(w x) * Real.log (posterior w p q x)
    by_cases he : posterior w p q x = 1
    · simp [he]
    · rw [coeff, mul_assoc, mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm he))]
      ring
  simp_rw [sum_add_distrib]
  rw [h, sum_comm, h]
  ring

private theorem positive_pair {p : X → A} {x y : X}
    (hw : ∀ u, 0 ≤ w u) (h : pair w p x y ≠ 0) :
    0 < w x ∧ 0 < w y ∧ p y = p x := by
  have hx : 0 < w x := (hw x).lt_of_ne (by intro e; exact h (by simp [pair,← e]))
  have hy : 0 < w y := (hw y).lt_of_ne (by intro e; exact h (by simp [pair,← e]))
  have he : p y = p x := by by_contra hne; exact h (by simp [pair,hne])
  exact ⟨hx,hy,he⟩

theorem pair_bound (hw : ∀ x, 0 ≤ w x) (p : X → A) {q : X → ℝ} {L : ℝ}
    (hL : ∀ x y, p x = p y → |q x - q y| ≤ L) (x y : X) :
    4 * Real.log 2 * (pair w p x y * (q x - q y)^2) ≤ L^2 *
      (off w p q x y * coeff (posterior w p q x) +
       off w p q y x * coeff (posterior w p q y)) := by
  by_cases hq : q y = q x
  · simp [off,hq]
  rw [off, if_neg hq, off, if_neg (Ne.symm hq), pair_symm w p y, ← mul_add]
  by_cases hz : pair w p x y = 0
  · simp [hz]
  obtain ⟨hx,hy,hp⟩ := positive_pair hw hz
  have hpos (u : X) (hu : 0 < w u) : 0 < posterior w p q u :=
    div_pos (Entropy.mass_pos hw (fun v => (p v,q v)) hu) (Entropy.mass_pos hw p hu)
  have hsum : posterior w p q x + posterior w p q y ≤ 1 := by
    rw [posterior, posterior, hp, div_add_div_same, div_le_iff₀ (Entropy.mass_pos hw p hx), one_mul]
    exact Entropy.split_mass hw p q (Ne.symm hq)
  have hpair : 0 ≤ pair w p x y := by
    rw [pair, if_pos hp]
    exact mul_nonneg (div_nonneg hx.le (Entropy.mass_pos hw p hx).le) hy.le
  have hsq : (q x - q y)^2 ≤ L^2 := sq_le_sq.mpr ((hL x y hp.symm).trans (le_abs_self _))
  have hcoeff := coeff_pair (hpos x hx) (hpos y hy) hsum
  have hlog : 0 ≤ 4 * Real.log 2 :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  calc
    _ ≤ 4 * Real.log 2 * (pair w p x y * L^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hpair) hlog
    _ = L^2 * (pair w p x y * (4 * Real.log 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcoeff hpair) (sq_nonneg _)

/-- A uniform diameter bound is needed only within each fiber of the reading. -/
theorem irreducible_entropy (hw : ∀ x, 0 ≤ w x) {p : X → A} {q : X → ℝ} {L : ℝ}
    (hL : ∀ x y, p x = p y → |q x - q y| ≤ L) :
    4 * Real.log 2 * irreducible w p q ≤ L^2 * Entropy.cond w q p := by
  have h := sum_le_sum (s := univ) fun x _ =>
    sum_le_sum (s := univ) fun y _ => pair_bound hw p hL x y
  simp_rw [← mul_sum] at h
  rw [pair_variance hw, pair_entropy hw] at h
  linarith only [h]

theorem optimal_entropy (hw : ∀ x, 0 ≤ w x) {p : X → A} {q : X → ℝ} {L : ℝ}
    (hL : ∀ x y, p x = p y → |q x - q y| ≤ L) {F : Set (A → ℝ)} (hF : F.Nonempty) :
    4 * Real.log 2 * (optimal w p q F - penalty w p q F) ≤ L^2 * Entropy.cond w q p := by
  rw [optimal_decomposition hw p q hF, add_sub_cancel_right]
  exact irreducible_entropy hw hL


/-- Two equiprobable atoms attaining the sharp bound with diameter one. -/
theorem binary_equality :
    ∃ (u : Bool → ℝ) (p : Bool → Unit) (q : Bool → ℝ),
      (∀ x, 0 < u x) ∧ (∑ x, u x) = 1 ∧
      (∀ x y, p x = p y → |q x - q y| ≤ 1) ∧
      irreducible u p q = 1/4 ∧ Entropy.cond u q p = Real.log 2 := by
  let u : Bool → ℝ := fun _ => 1/2
  let p : Bool → Unit := fun _ => ()
  let q : Bool → ℝ := fun x => if x then 1 else 0
  refine ⟨u,p,q,fun _ => by norm_num [u], by norm_num [u,Fintype.sum_bool], ?_, ?_, ?_⟩
  · intro x y _
    cases x <;> cases y <;> norm_num [q]
  · rw [← mul_right_inj' (by norm_num : (2:ℝ) ≠ 0),
      ← pair_variance (fun _ => by norm_num [u])]
    norm_num [pair,Entropy.mass,u,p,q,Fintype.sum_bool]
  · rw [Entropy.cond_diff (fun _ => by norm_num [u])]
    norm_num [Entropy.mass,u,p,q,Fintype.sum_bool, Real.log_div]
    ring

/-- Any constant multiplying the squared loss in a universal bound cannot exceed 4 log 2. -/
theorem sharp_multiplier {c : ℝ}
    (h : ∀ (u : Bool → ℝ) (p : Bool → Unit) (q : Bool → ℝ),
       (∀ x, 0 < u x) → (∑ x, u x) = 1 →
       (∀ x y, p x = p y → |q x - q y| ≤ 1) →
       c * irreducible u p q ≤ Entropy.cond u q p) : c ≤ 4 * Real.log 2 := by
  obtain ⟨u,p,q,hp,hs,hd,hr,he⟩ := binary_equality
  have hh := h u p q hp hs hd
  rw [hr,he] at hh
  linarith

end ShadeInfo.RiskEntropy
