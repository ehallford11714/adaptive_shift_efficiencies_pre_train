import SharpApprox
import Mathlib.Tactic.Module

/-!
# A regular simplex gives a lower bound in every dimension

The same vertex occurs at opposite times, so the intercept of any affine
fit encloses all vertices with the same radius. Summing squared distances
over the simplex gives the required bound on this radius.
-/
noncomputable section
namespace Sharp
open Finset
variable {d : ℕ}

/-- The standard coordinate vectors and one extra vertex form a simplex
of side length √2 in the original coordinate space. -/
theorem exists_simplex (d : ℕ) :
    ∃ v : Fin (d+1) → Space d, ∀ i j, ‖v i - v j‖ ^ 2 =
      2 - (if i = j then 2 else 0) := by
  let a : ℝ := 1 / (1 + Real.sqrt (d + 1))
  have ha : d * a ^ 2 + 2 * a = 1 := by
    have hs := Real.sq_sqrt (show 0 ≤ (d : ℝ) + 1 by positivity)
    dsimp [a]
    field_simp
    nlinarith only [hs, congrArg (fun x : ℝ => x * Real.sqrt (d+1)) hs]
  let u : Space d := (EuclideanSpace.equiv (Fin d) ℝ).symm (fun _ => -a)
  have hu : ∀ i, u i = -a := fun _ => rfl
  have hn : ‖u‖ ^ 2 = d * a ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [hu, Real.norm_eq_abs, sq_abs]
  let e : Fin d → Space d := fun i => EuclideanSpace.single i 1
  have hue (i : Fin d) : ‖e i - u‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, hn]
    simp only [e, EuclideanSpace.inner_single_left, hu, EuclideanSpace.norm_single,
      norm_one, map_one, one_mul]
    linarith
  let v : Fin (d+1) → Space d := Fin.cons u e
  refine ⟨v, ?_⟩
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · simp
  · rw [norm_sub_rev]
    simpa [v, Ne.symm (Fin.succ_ne_zero _)] using hue _
  · simpa [v] using hue _
  · rename_i i j
    by_cases h : i = j
    · subst j
      simp
    · simp [v, e, norm_sub_sq_real, EuclideanSpace.inner_single_left,
        EuclideanSpace.single_apply, h]
      ring

/-- Summing the squared distances after translation by an arbitrary center. -/
theorem simplex_radius (v : Fin (d+1) → Space d)
    (hv : ∀ i j, ‖v i - v j‖ ^ 2 = 2 - (if i = j then 2 else 0))
    (c : Space d) {r : ℝ} (hc : ∀ i, ‖v i - c‖ ≤ r) :
    (d : ℝ) ≤ (d+1) * r ^ 2 := by
  let w := fun i => v i - c
  have hd : (∑ i, ∑ j, ‖w i - w j‖ ^ 2) = (d+1 : ℝ) * (2*d) := by
    simp [w, sub_sub_sub_cancel_right, hv, sum_sub_distrib]
    ring
  have hs : (∑ i, ‖w i‖ ^ 2) ≤ (d+1 : ℝ) * r ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin (d+1), r ^ 2 :=
        sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hc i) _
      _ = _ := by simp
  have he : (∑ i, ∑ j, ‖w i - w j‖ ^ 2) =
      2 * (d+1 : ℝ) * (∑ i, ‖w i‖ ^ 2) - 2 * ‖∑ i, w i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum, norm_sub_sq_real, sum_add_distrib, sum_sub_distrib,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    push_cast
    ring
  have hp : 0 < (d : ℝ) + 1 := by positivity
  suffices (d : ℝ) ≤ ∑ i, ‖w i‖ ^ 2 from this.trans hs
  apply le_of_mul_le_mul_left _ hp
  linarith only [he, hd, sq_nonneg ‖∑ i, w i‖]

/-- Symmetric copies of any finite configuration force an enclosing
ball of radius at most its diameter times the sharp constant. -/
theorem symmetric_center (v : Fin (d+1) → Space d) {δ : ℝ} (hδ : 0 ≤ δ)
    (hdiam : ∀ i j, ‖v i - v j‖ ≤ δ) :
    ∃ c : Space d, ∀ i, ‖v i - c‖ ≤ const d * δ := by
  classical
  let t : Fin (d+1) → ℝ := fun i => i.val
  have ht : Function.Injective t := by
    intro i j h
    apply Fin.ext
    exact_mod_cast (show (i.val : ℝ) = j.val from h)
  let f : ℝ → Space d := fun x => Function.extend t v (fun _ => v 0) |x|
  have fp (i) : f (t i) = v i := by
    have hp : 0 ≤ t i := Nat.cast_nonneg _
    dsimp only [f]
    rw [abs_of_nonneg hp, ht.extend_apply]
  have fm (i) : f (-t i) = v i := by simpa only [f, abs_neg] using fp i
  let s := (univ.image t) ∪ (univ.image (fun i => -t i))
  have hf (x : ℝ) (hx : x ∈ s) : ∃ i, f x = v i := by
    rcases mem_union.mp hx with h | h
    · obtain ⟨i, _, rfl⟩ := mem_image.mp h
      exact ⟨i, fp i⟩
    · obtain ⟨i, _, rfl⟩ := mem_image.mp h
      exact ⟨i, fm i⟩
  have hD : Defect (s : Set ℝ) f δ := by
    intro x hx y hy z hz hxy hyz
    obtain ⟨i, hi⟩ := hf x hx
    obtain ⟨j, hj⟩ := hf y hy
    obtain ⟨k, hk⟩ := hf z hz
    let p := (y - x)/(z - x)
    have hp : 0 < z - x := sub_pos.mpr (hxy.trans hyz)
    have hp0 : 0 ≤ p := div_nonneg (sub_nonneg.mpr hxy.le) hp.le
    have hp1 : 0 ≤ 1-p :=
      sub_nonneg.mpr ((div_le_one hp).mpr (sub_le_sub_right hyz.le x))
    rw [hi,hj,hk]
    change ‖v j - ((1-p) • v i + p • v k)‖ ≤ δ
    rw [show v j - ((1-p) • v i + p • v k) =
      (1-p) • (v j - v i) + p • (v j - v k) by module]
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hp0, Real.norm_of_nonneg hp1]
    linarith only [mul_le_mul_of_nonneg_left (hdiam j i) hp1,
      mul_le_mul_of_nonneg_left (hdiam j k) hp0]
  obtain ⟨a,b,hab⟩ := good_fit (const_nonneg d) (good_const d) s f δ hδ hD
  refine ⟨a, fun i => ?_⟩
  have h₁ := hab (t i) (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
  have h₂ := hab (-t i) (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
  rw [fp] at h₁
  rw [fm] at h₂
  have h := (norm_add_le _ _).trans (add_le_add h₁ h₂)
  rw [show (v i - (a + t i • b)) + (v i - (a + -t i • b)) =
    (2 : ℝ) • (v i - a) by module, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  linarith only [h]

/-- The Euclidean simplex lower bound for all dimensions. -/
theorem simplex_lower (d : ℕ) : Real.sqrt ((d : ℝ) / (2 * (d+1))) ≤ const d := by
  obtain ⟨v,hv⟩ := exists_simplex d
  have hdiam (i j) : ‖v i - v j‖ ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (norm_nonneg _) (by norm_num), hv]
    split <;> norm_num
  obtain ⟨c,hc⟩ := symmetric_center v (Real.sqrt_nonneg _) hdiam
  have h := simplex_radius v hv c hc
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h
  exact Real.sqrt_le_iff.mpr ⟨const_nonneg d, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

end Sharp
