import SharpBasic

/-!
# Real and complex versions of Euclidean affine stability

The parameter and mixing weights are real. The output may be complex.
Preserving the Hilbert norm is essential for these isometric identities.
-/

namespace Sharp
open Set

/-- Universal affine stability for a real normed space as target. -/
def CurveGood (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (C : ℝ) : Prop :=
  ∀ (f : ℝ → V) (δ : ℝ), 0 ≤ δ →
    ContinuousOn f (Icc (0 : ℝ) 1) →
    Defect (Icc (0 : ℝ) 1) f δ → Fit (Icc (0 : ℝ) 1) f (C*δ)

/-- The corresponding best constant. -/
noncomputable def curveConst (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ CurveGood V C}

section Transport
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem defect_isometry (e : V ≃ₗᵢ[ℝ] W) {s : Set ℝ} {f : ℝ → V} {δ : ℝ}
    (h : Defect s f δ) : Defect s (e ∘ f) δ := by
  intro x hx y hy z hz hxy hyz
  have h' := h x hx y hy z hz hxy hyz
  rw [← e.norm_map, map_sub, map_add, map_smul, map_smul] at h'
  exact h'

theorem fit_isometry (e : V ≃ₗᵢ[ℝ] W) {s : Set ℝ} {f : ℝ → V} {r : ℝ}
    (h : Fit s f r) : Fit s (e ∘ f) r := by
  obtain ⟨a,b,hab⟩ := h
  refine ⟨e a,e b,?_⟩
  intro t ht
  have h' := hab t ht
  rw [← e.norm_map, map_sub, map_add, map_smul] at h'
  exact h'

theorem curveGood_map (e : V ≃ₗᵢ[ℝ] W) {C : ℝ} (h : CurveGood V C) :
    CurveGood W C := by
  intro f δ hδ hf hd
  have hfit := h (e.symm ∘ f) δ hδ (e.symm.continuous.comp_continuousOn hf)
    (defect_isometry e.symm hd)
  have he : e ∘ (e.symm ∘ f) = f := funext fun x => e.apply_symm_apply (f x)
  rw [← he]
  exact fit_isometry e hfit

theorem curveGood_equiv (e : V ≃ₗᵢ[ℝ] W) {C : ℝ} :
    CurveGood V C ↔ CurveGood W C := ⟨curveGood_map e, curveGood_map e.symm⟩

theorem curveConst_equiv (e : V ≃ₗᵢ[ℝ] W) :
    curveConst V = curveConst W := by
  unfold curveConst
  congr 1
  ext C
  exact and_congr_right fun _ => curveGood_equiv e

end Transport

/-- Real coordinates along 1 and i preserve exactly the Euclidean mixing problem. -/
theorem complex_iff {C : ℝ} : CurveGood ℂ C ↔ Good 2 C :=
  curveGood_equiv Complex.orthonormalBasisOneI.repr

theorem complex_constant : curveConst ℂ = const 2 :=
  curveConst_equiv Complex.orthonormalBasisOneI.repr

/-- Coordinate expression for any finite-dimensional real inner product space. -/
noncomputable def realChart (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {n : ℕ} (hn : Module.finrank ℝ V = n) : V ≃ₗᵢ[ℝ] Space n :=
  ((stdOrthonormalBasis ℝ V).reindex (finCongr hn)).repr

theorem complex_rank (d : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin d)) = 2*d := by
  have h : Module.finrank ℝ ℂ = 2 := by
    rw [Module.finrank_eq_card_basis Complex.orthonormalBasisOneI.toBasis, Fintype.card_fin]
  rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin d)), h,
    finrank_euclideanSpace_fin]

theorem complex_fin_iff (d : ℕ) {C : ℝ} :
    CurveGood (EuclideanSpace ℂ (Fin d)) C ↔ Good (2*d) C :=
  curveGood_equiv (realChart _ (complex_rank d))

theorem complex_fin_constant (d : ℕ) :
    curveConst (EuclideanSpace ℂ (Fin d)) = const (2*d) :=
  curveConst_equiv (realChart _ (complex_rank d))

end Sharp
