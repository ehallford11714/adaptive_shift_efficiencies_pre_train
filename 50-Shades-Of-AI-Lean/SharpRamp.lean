import SharpPolynomial
import SharpAlgebra
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Normalized monotone calibrations

Subtract the line joining each channel's endpoints, scale every channel by a
common positive factor, then add the identity. This produces endpoint-preserving,
strictly increasing polynomials with derivative uniformly as close to one as
desired. Both error bounds transform by exactly the same factor.
-/
noncomputable section
set_option autoImplicit false
namespace Sharp
open Set
open scoped Polynomial

variable {d : ℕ} {C η : ℝ}

/-- An increasing polynomial calibration in each channel, with fixed endpoints
    and a prescribed tolerance for deviations from unit slope. -/
def IsRamp (p : Fin d → ℝ[X]) (η : ℝ) : Prop :=
  ∀ i, (p i).eval 0 = 0 ∧ (p i).eval 1 = 1 ∧
    StrictMonoOn (fun t => (p i).eval t) (Icc (0 : ℝ) 1) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, |(p i).derivative.eval t - 1| ≤ η

theorem IsRamp.mapsTo {p : Fin d → ℝ[X]} (h : IsRamp p η) (i : Fin d) :
    MapsTo (fun t => (p i).eval t) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
  obtain ⟨h0,h1,hm,_⟩ := h i
  intro t ht
  exact ⟨h0.ge.trans (hm.monotoneOn (left_mem_Icc.mpr zero_le_one) ht ht.1),
    (hm.monotoneOn ht (right_mem_Icc.mpr zero_le_one) ht.2).trans h1.le⟩

def RampGood (d : ℕ) (η C : ℝ) : Prop :=
  ∀ (p : Fin d → ℝ[X]), IsRamp p η → ∀ (δ : ℝ), 0 ≤ δ →
    Defect (Icc 0 1) (polyCurve p) δ → Fit (Icc 0 1) (polyCurve p) (C*δ)

/-- The polynomial remaining after subtraction of the endpoint chord. -/
def detrend (p : ℝ[X]) : ℝ[X] :=
  p - Polynomial.C (p.eval 0) - Polynomial.X * Polynomial.C (p.eval 1 - p.eval 0)

def normalizePoly (p : ℝ[X]) (k : ℝ) : ℝ[X] :=
  Polynomial.X + Polynomial.C k * detrend p

theorem normalizePoly_zero (p : ℝ[X]) (k : ℝ) : (normalizePoly p k).eval 0 = 0 := by
  simp [normalizePoly, detrend]

theorem normalizePoly_one (p : ℝ[X]) (k : ℝ) : (normalizePoly p k).eval 1 = 1 := by
  simp [normalizePoly, detrend]

theorem normalizePoly_slope (p : ℝ[X]) (k t : ℝ) :
    (normalizePoly p k).derivative.eval t - 1 = k * (detrend p).derivative.eval t := by
  simp [normalizePoly, Polynomial.derivative_mul]

theorem normalizePoly_curve (p : Fin d → ℝ[X]) (k : ℝ) :
    ∃ a b : Space d, polyCurve (fun i => normalizePoly (p i) k) =
      fun t => k • polyCurve p t + (a + t • b) := by
  let u : Space d := (WithLp.equiv 2 (Fin d → ℝ)).symm fun _ => 1
  refine ⟨(-k) • polyCurve p 0, u - k • (polyCurve p 1 - polyCurve p 0),?_⟩
  funext t
  ext i
  have hu : u i = 1 := rfl
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hu,
    polyCurve_apply, normalizePoly, detrend, RCLike.ofReal_real_eq_id, id_eq,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X]
  ring

/-- A single gain works for every channel. -/
theorem exists_ramp (p : Fin d → ℝ[X]) (hη : 0 < η) :
    ∃ k : ℝ, 0 < k ∧ IsRamp (fun i => normalizePoly (p i) k) η := by
  choose B hB using fun i => (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (detrend (p i)).derivative.continuous.continuousOn
  obtain ⟨M,hM⟩ := (finite_range B).bddAbove
  let τ := min η (1/2)
  have hτ : 0 < τ := lt_min hη (by norm_num)
  let k := τ / (|M| + 1)
  have hk : 0 < k := by unfold k; positivity
  have hb (i : Fin d) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      |(normalizePoly (p i) k).derivative.eval t - 1| ≤ τ := by
    have h : |(detrend (p i)).derivative.eval t| ≤ |M| + 1 := by
      rw [← Real.norm_eq_abs]
      exact (hB i t ht).trans ((hM (mem_range_self i)).trans
        ((le_abs_self M).trans (by linarith)))
    rw [normalizePoly_slope, abs_mul, abs_of_pos hk]
    exact (mul_le_mul_of_nonneg_left h hk.le).trans_eq (div_mul_cancel₀ _ (by positivity))
  refine ⟨k,hk,fun i => ⟨normalizePoly_zero _ _,normalizePoly_one _ _,?_,
    fun t ht => (hb i t ht).trans (min_le_left _ _)⟩⟩
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (normalizePoly (p i) k).continuous.continuousOn
  intro t ht
  rw [Polynomial.deriv]
  have h := (abs_le.mp (hb i t (interior_subset ht))).1
  have hh : τ ≤ 1/2 := min_le_right _ _
  linarith

/-- The restricted test class has exactly the same admissible bounds. -/
theorem ramp_iff (hη : 0 < η) : RampGood d η C ↔ Good d C := by
  rw [← real_polynomial_iff]
  constructor
  · intro h p δ hδ hd
    obtain ⟨k,hk,hr⟩ := exists_ramp p hη
    obtain ⟨a,b,he⟩ := normalizePoly_curve p k
    have hg := h _ hr (|k| * δ) (mul_nonneg (abs_nonneg _) hδ)
    rw [he, mul_left_comm C, defect_add_line_iff, fit_add_line_iff,
      defect_smul_iff hk.ne', fit_smul_iff hk.ne'] at hg
    exact hg hd
  · exact fun h p _ => h p

theorem ramp_constant (d : ℕ) (hη : 0 < η) :
    sInf {C : ℝ | 0 ≤ C ∧ RampGood d η C} = const d := by
  unfold const
  congr 1
  ext C
  exact and_congr_right fun _ => ramp_iff hη

end Sharp
