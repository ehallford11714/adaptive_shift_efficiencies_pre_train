import SharpScalar

/-!
# Comparison across Euclidean dimensions

Contractive linear maps transport chord bounds and errors of specific fits.
Extension by zero and restriction of coordinates give dimension monotonicity.
Independent scalar fits give an upper bound valid in every dimension.
-/

set_option autoImplicit false
noncomputable section
namespace Sharp

section Maps

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {s : Set ℝ} {f : ℝ → V} {r : ℝ}

theorem Defect.contract (h : Defect s f r) (P : V →ₗ[ℝ] W)
    (hP : ∀ v, ‖P v‖ ≤ ‖v‖) : Defect s (P ∘ f) r := by
  intro x hx y hy z hz hxy hyz
  simpa only [map_sub, map_add, map_smul, Function.comp_apply]
    using (hP _).trans (h x hx y hy z hz hxy hyz)

theorem Fit.contract (h : Fit s f r) (P : V →ₗ[ℝ] W)
    (hP : ∀ v, ‖P v‖ ≤ ‖v‖) : Fit s (P ∘ f) r := by
  obtain ⟨a,b,hab⟩ := h
  refine ⟨P a, P b, fun t ht => ?_⟩
  simpa only [map_sub, map_add, map_smul, Function.comp_apply]
    using (hP _).trans (hab t ht)

end Maps

namespace Dim

variable {m d : ℕ}

def vec (x : Fin d → ℝ) : Space d := (WithLp.equiv _ _).symm x

theorem vec_apply (x : Fin d → ℝ) (i : Fin d) : vec x i = x i := rfl

/-- Keep just the first m coordinates. -/
def restrict (h : m ≤ d) : Space d →ₗ[ℝ] Space m where
  toFun x := vec (fun i => x (Fin.castLE h i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem norm_restrict (h : m ≤ d) (x : Space d) : ‖restrict h x‖ ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  change (∑ i : Fin m, ‖x (Fin.castLE h i)‖^2) ≤ _
  let S := Finset.univ.image (Fin.castLE h)
  have he : ∑ i ∈ S, ‖x i‖^2 = ∑ i : Fin m, ‖x (Fin.castLE h i)‖^2 :=
    Finset.sum_image (fun _ _ _ _ he => Fin.castLE_injective h he)
  rw [← he]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    (fun _ _ _ => sq_nonneg _)

/-- Append d−m zero coordinates. -/
def extendZero (_h : m ≤ d) : Space m →ₗ[ℝ] Space d where
  toFun x := vec (fun i => if hi : i.val < m then x ⟨i.val,hi⟩ else 0)
  map_add' x y := by
    apply PiLp.ext
    intro i
    simp only [vec_apply, PiLp.add_apply]
    split <;> simp
  map_smul' a x := by
    apply PiLp.ext
    intro i
    simp only [vec_apply, PiLp.smul_apply, RingHom.id_apply]
    split <;> simp

theorem extend_apply (h : m ≤ d) (x : Space m) (i : Fin d) :
    extendZero h x i = if hi : i.val < m then x ⟨i.val,hi⟩ else 0 := rfl

theorem extend_cast (h : m ≤ d) (x : Space m) (i : Fin m) :
    extendZero h x (Fin.castLE h i) = x i := by
  rw [extend_apply, dif_pos (show (Fin.castLE h i).val < m from i.isLt)]
  rfl

theorem recover (h : m ≤ d) (x : Space m) : restrict h (extendZero h x) = x :=
  PiLp.ext (fun i => extend_cast h x i)

theorem norm_extend (h : m ≤ d) (x : Space m) : ‖extendZero h x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  symm
  apply Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h)
  · intro i hi
    have hle : ¬i.val < m := fun hlt => hi ⟨⟨i.val,hlt⟩,rfl⟩
    simp [extend_apply, hle]
  · intro i
    rw [extend_cast]

def channel (i : Fin d) : Space d →ₗ[ℝ] Space 1 where
  toFun x := vec (fun _ => x i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem norm_channel (i : Fin d) (x : Space d) : ‖channel i x‖ ≤ ‖x‖ := by
  have he : channel i x = EuclideanSpace.single (0 : Fin 1) (x i) := by
    apply PiLp.ext
    intro j
    have hj : j = 0 := Subsingleton.elim j 0
    rw [EuclideanSpace.single_apply, if_pos hj]
    rfl
  rw [he, EuclideanSpace.norm_single]
  exact PiLp.norm_apply_le x i

theorem norm_of_channels (x : Space d) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ i, ‖x i‖ ≤ r) : ‖x‖ ≤ Real.sqrt d * r := by
  rw [EuclideanSpace.norm_eq]
  calc
    _ ≤ Real.sqrt (∑ _i : Fin d, r^2) := Real.sqrt_le_sqrt
      (Finset.sum_le_sum fun i _ => (sq_le_sq₀ (norm_nonneg _) hr).mpr (h i))
    _ = Real.sqrt d * r := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
        Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hr]

end Dim

open Dim

/-- Any universal bound in dimension d remains true in every smaller dimension. -/
theorem good_mono_dim {m d : ℕ} (hmd : m ≤ d) {C : ℝ} (h : Good d C) : Good m C := by
  intro f δ hδ hcont hD
  have hcont' := (extendZero hmd).continuous_of_finiteDimensional.comp_continuousOn hcont
  have hD' := hD.contract (extendZero hmd) (fun x => (norm_extend hmd x).le)
  have hfit := (h _ _ hδ hcont' hD').contract (restrict hmd) (norm_restrict hmd)
  simpa only [Function.comp_def, recover] using hfit

/-- Assemble d independent scalar fits in the Euclidean output norm. -/
theorem good_sqrt_half (d : ℕ) : Good d (Real.sqrt d / 2) := by
  intro f δ hδ hcont hD
  have hfit (i : Fin d) : Fit (Set.Icc 0 1) (channel i ∘ f) ((1/2)*δ) :=
    good_half _ δ hδ ((channel i).continuous_of_finiteDimensional.comp_continuousOn hcont)
      (hD.contract (channel i) (norm_channel i))
  choose a b hab using hfit
  let A := vec (fun i => a i 0)
  let B := vec (fun i => b i 0)
  refine ⟨A, B, fun t ht => ?_⟩
  rw [show Real.sqrt d / 2 * δ = Real.sqrt d * ((1/2)*δ) by ring]
  apply norm_of_channels _ _ (by positivity)
  intro i
  exact (PiLp.norm_apply_le ((channel i ∘ f) t - (a i + t • b i)) (0 : Fin 1)).trans
    (hab i t ht)

end Sharp
