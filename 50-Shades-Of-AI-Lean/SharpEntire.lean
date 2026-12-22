import SharpComplex
import SharpContact
import SharpTopology
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Entire functions and polynomial traces

The sharp Euclidean constant for two channels is unchanged if the two
coordinates come from a complex polynomial or an entire function on the
real unit interval. Only values on this interval enter the error bounds.
No claim about approximation on an open complex domain is needed.
-/
namespace Sharp
open Set
open scoped Polynomial

/-- The target is complex with its usual modulus. -/
def PolyGood (C : ℝ) : Prop :=
  ∀ (p : ℂ[X]) (δ : ℝ), 0 ≤ δ →
    Defect (Icc 0 1) (fun t : ℝ => p.eval (t : ℂ)) δ →
    Fit (Icc 0 1) (fun t : ℝ => p.eval (t : ℂ)) (C*δ)

/-- Entire functions tested only along the real segment. -/
def EntireGood (C : ℝ) : Prop :=
  ∀ (g : ℂ → ℂ), Differentiable ℂ g →
    ∀ (δ : ℝ), 0 ≤ δ → Defect (Icc 0 1) (fun t : ℝ => g (t : ℂ)) δ →
    Fit (Icc 0 1) (fun t : ℝ => g (t : ℂ)) (C*δ)

theorem EntireGood.poly {C : ℝ} (h : EntireGood C) : PolyGood C :=
  fun p => h (fun z => p.eval z) p.differentiable

theorem CurveGood.entire {C : ℝ} (h : CurveGood ℂ C) : EntireGood C := by
  intro g hg δ hδ hd
  exact h _ δ hδ (hg.continuous.comp Complex.continuous_ofReal).continuousOn hd

/-- Apply real Weierstrass separately to real and imaginary parts,
    combining the approximants as one holomorphic polynomial. -/
theorem polynomial_trace_dense (f : ℝ → ℂ) (hf : ContinuousOn f (Icc 0 1))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ p : ℂ[X], ∀ t ∈ Icc (0 : ℝ) 1, ‖p.eval (t : ℂ) - f t‖ ≤ ε := by
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 (Complex.re ∘ f)
    (Complex.continuous_re.comp_continuousOn hf) (ε/2) (half_pos hε)
  obtain ⟨q,hq⟩ := exists_polynomial_near_of_continuousOn 0 1 (Complex.im ∘ f)
    (Complex.continuous_im.comp_continuousOn hf) (ε/2) (half_pos hε)
  refine ⟨p.map Complex.ofRealHom + q.map Complex.ofRealHom * Polynomial.C Complex.I,?_⟩
  intro t ht
  have ev (r : ℝ[X]) : (r.map Complex.ofRealHom).eval (t : ℂ) = ((r.eval t : ℝ) : ℂ) := by
    rw [Polynomial.eval_map]
    exact Polynomial.eval₂_at_apply Complex.ofRealHom t
  rw [Polynomial.eval_add, Polynomial.eval_mul, ev, ev, Polynomial.eval_C]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  have H := add_le_add (hp t ht).le (hq t ht).le
  simpa [Function.comp, add_halves] using H

/-- Stability bounds extend from any uniformly dense test family to the full
    continuous class, using finite-dimensional compactness of affine fits. -/
theorem curveGood_of_dense {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {C : ℝ} {P : (ℝ → V) → Prop}
    (dense : ∀ f : ℝ → V, ContinuousOn f (Icc 0 1) → ∀ ε : ℝ, 0 < ε →
      ∃ g, P g ∧ ∀ t ∈ Icc (0 : ℝ) 1, ‖g t - f t‖ ≤ ε)
    (good : ∀ g, P g → ∀ δ : ℝ, 0 ≤ δ →
      Defect (Icc 0 1) g δ → Fit (Icc 0 1) g (C*δ)) : CurveGood V C := by
  intro f δ hδ hf hd
  have H : ∀ r ∈ Ioi (C*δ), Fit (Icc 0 1) f r := by
    intro r hr
    have hp : 0 < 2*|C|+1 := by positivity
    let ε := (r-C*δ) / (2*|C|+1)
    have hε : 0 < ε := div_pos (sub_pos.mpr hr) hp
    obtain ⟨g,hg,he⟩ := dense f hf ε hε
    have hw := good g hg (δ+2*ε) (by positivity) (hd.perturb he)
    have he' : ∀ t ∈ Icc (0 : ℝ) 1, ‖f t - g t‖ ≤ ε := fun t ht => by
      rw [norm_sub_rev]
      exact he t ht
    obtain ⟨a,b,hfit⟩ := hw.perturb he'
    have e₁ : ε * (2*|C|+1) = r-C*δ := div_mul_cancel₀ _ hp.ne'
    have e₂ : C*ε ≤ |C| * ε := mul_le_mul_of_nonneg_right (le_abs_self _) hε.le
    have et : C * (δ + 2*ε) + ε ≤ r := by linarith only [e₁,e₂]
    exact ⟨a,b,fun t ht => (hfit t ht).trans et⟩
  obtain ⟨a,b,hfit⟩ := fit_all_thresholds f _ nonempty_Ioi H
  refine ⟨a,b,fun t ht => le_of_forall_pos_le_add (fun ε hε => ?_)⟩
  exact hfit _ (lt_add_of_pos_right _ hε) t ht

theorem PolyGood.full {C : ℝ} (h : PolyGood C) : CurveGood ℂ C := by
  let P : (ℝ → ℂ) → Prop := fun g => ∃ p : ℂ[X], g = fun t : ℝ => p.eval (t : ℂ)
  apply curveGood_of_dense (P := P)
  · intro f hf ε hε
    obtain ⟨p,hp⟩ := polynomial_trace_dense f hf ε hε
    exact ⟨_,⟨p,rfl⟩,hp⟩
  · rintro g ⟨p,rfl⟩
    exact h p

theorem complex_polynomial_iff {C : ℝ} : PolyGood C ↔ Good 2 C :=
  ⟨fun h => complex_iff.mp h.full, fun h => (complex_iff.mpr h).entire.poly⟩

theorem entire_iff {C : ℝ} : EntireGood C ↔ Good 2 C :=
  ⟨fun h => complex_polynomial_iff.mp h.poly, fun h => (complex_iff.mpr h).entire⟩

theorem polynomial_constant :
    sInf {C : ℝ | 0 ≤ C ∧ PolyGood C} = const 2 := by
  unfold const
  congr 1
  ext C
  exact and_congr_right fun _ => complex_polynomial_iff

theorem entire_constant :
    sInf {C : ℝ | 0 ≤ C ∧ EntireGood C} = const 2 := by
  unfold const
  congr 1
  ext C
  exact and_congr_right fun _ => entire_iff

end Sharp
