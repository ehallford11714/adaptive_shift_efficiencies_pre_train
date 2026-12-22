import SharpEntire

/-!
# Finite-dimensional polynomial curves

Uniform polynomial approximation in each coordinate transfers the full
continuous stability problem to polynomial traces in every dimension.
Here all input parameters and convex weights are real.
-/
noncomputable section
set_option autoImplicit false
namespace Sharp
open Set
open scoped Polynomial

variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}

/-- Restrict a vector of polynomials to the real axis. -/
def polyCurve (p : Fin d → 𝕜[X]) (t : ℝ) : EuclideanSpace 𝕜 (Fin d) :=
  (WithLp.equiv 2 (Fin d → 𝕜)).symm fun i => (p i).eval (t : 𝕜)

theorem polyCurve_apply (p : Fin d → 𝕜[X]) (t : ℝ) (i : Fin d) :
    polyCurve p t i = (p i).eval (t : 𝕜) := rfl

theorem polyCurve_continuous (p : Fin d → 𝕜[X]) : Continuous (polyCurve p) :=
  (PiLp.continuous_equiv_symm 2 (fun _ : Fin d => 𝕜)).comp
    (continuous_pi fun i => (p i).continuous.comp RCLike.continuous_ofReal)

def VectorPolyGood (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) (C : ℝ) : Prop :=
  ∀ (p : Fin d → 𝕜[X]) (δ : ℝ), 0 ≤ δ →
    Defect (Icc 0 1) (polyCurve p) δ → Fit (Icc 0 1) (polyCurve p) (C*δ)

theorem vector_polynomial_dense
    (dense : ∀ g : ℝ → 𝕜, ContinuousOn g (Icc 0 1) → ∀ ε : ℝ, 0 < ε →
      ∃ q : 𝕜[X], ∀ t ∈ Icc (0 : ℝ) 1, ‖q.eval (t : 𝕜) - g t‖ ≤ ε)
    (f : ℝ → EuclideanSpace 𝕜 (Fin d)) (hf : ContinuousOn f (Icc 0 1))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ p : Fin d → 𝕜[X], ∀ t ∈ Icc (0 : ℝ) 1, ‖polyCurve p t - f t‖ ≤ ε := by
  let τ := ε / ((d : ℝ) + 1)
  have hτ : 0 < τ := by unfold τ; positivity
  have hf' (i : Fin d) : ContinuousOn (fun t => f t i) (Icc 0 1) :=
    (PiLp.proj (𝕜 := 𝕜) 2 (fun _ : Fin d => 𝕜) i).continuous.comp_continuousOn hf
  choose p hp using fun i => dense _ (hf' i) τ hτ
  refine ⟨p, fun t ht => ?_⟩
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨hε.le, ?_⟩
  calc
    ∑ i, ‖(polyCurve p t - f t) i‖^2 ≤ ∑ _i : Fin d, τ^2 := by
      exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hp i t ht) 2
    _ = d * τ^2 := by simp
    _ ≤ ((d : ℝ) + 1)^2 * τ^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      nlinarith [show 0 ≤ (d : ℝ) by positivity]
    _ = ε^2 := by
      rw [← mul_pow, show ((d : ℝ) + 1) * τ = ε by
        exact mul_div_cancel₀ _ (by positivity : (d : ℝ) + 1 ≠ 0)]

theorem vector_polynomial_iff {C : ℝ}
    (dense : ∀ g : ℝ → 𝕜, ContinuousOn g (Icc 0 1) → ∀ ε : ℝ, 0 < ε →
      ∃ q : 𝕜[X], ∀ t ∈ Icc (0 : ℝ) 1, ‖q.eval (t : 𝕜) - g t‖ ≤ ε) :
    VectorPolyGood 𝕜 d C ↔ CurveGood (EuclideanSpace 𝕜 (Fin d)) C := by
  constructor
  · intro h
    apply curveGood_of_dense (P := fun g => ∃ p : Fin d → 𝕜[X], g = polyCurve p)
    · intro f hf ε hε
      obtain ⟨p,hp⟩ := vector_polynomial_dense dense f hf ε hε
      exact ⟨_,⟨p,rfl⟩,hp⟩
    · rintro g ⟨p,rfl⟩
      exact h p
  · exact fun h p δ hδ => h _ δ hδ (polyCurve_continuous p).continuousOn

theorem real_polynomial_iff {C : ℝ} : VectorPolyGood ℝ d C ↔ Good d C := by
  apply vector_polynomial_iff
  intro g hg ε hε
  obtain ⟨q,hq⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg ε hε
  exact ⟨q,fun t ht => by rw [Real.norm_eq_abs]; exact (hq t ht).le⟩

theorem complex_vector_polynomial_iff {C : ℝ} :
    VectorPolyGood ℂ d C ↔ Good (2*d) C :=
  (vector_polynomial_iff polynomial_trace_dense).trans (complex_fin_iff d)

theorem real_polynomial_constant (d : ℕ) :
    sInf {C : ℝ | 0 ≤ C ∧ VectorPolyGood ℝ d C} = const d := by
  unfold const
  congr 1
  ext C
  exact and_congr_right fun _ => real_polynomial_iff

theorem complex_vector_polynomial_constant (d : ℕ) :
    sInf {C : ℝ | 0 ≤ C ∧ VectorPolyGood ℂ d C} = const (2*d) := by
  unfold const
  congr 1
  ext C
  exact and_congr_right fun _ => complex_vector_polynomial_iff

end Sharp
