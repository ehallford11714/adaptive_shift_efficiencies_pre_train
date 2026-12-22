import SharpPlanarUpper

/-!
# Passing from planar fits to arbitrary dimension

Project onto consecutive pairs of coordinates, with cyclic indexing.
Average the two estimates of each coordinate. Each planar error contributes
half its squared norm to the bound for the total squared error.
-/

set_option autoImplicit false
noncomputable section
namespace Sharp

namespace Pairs

variable {d : ℕ}

theorem rotate_ne (hd : 2 ≤ d) (i : Fin d) : i ≠ finRotate d i := by
  cases d with
  | zero => omega
  | succ n =>
    by_cases hi : i = Fin.last n
    · rw [hi, finRotate_last]
      intro he
      have h0 := congrArg Fin.val he
      rw [Fin.val_last, Fin.val_zero] at h0
      omega
    · intro h
      have he := coe_finRotate_of_ne_last hi
      rw [← h] at he
      omega

def proj (i j : Fin d) : Space d →ₗ[ℝ] Space 2 where
  toFun x := !₂[x i, x j]
  map_add' _ _ := by
    apply PiLp.ext
    intro k
    fin_cases k <;> rfl
  map_smul' _ _ := by
    apply PiLp.ext
    intro k
    fin_cases k <;> rfl

theorem sq_norm (x : Space d) : ‖x‖^2 = ∑ i, (x i)^2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp only [Real.norm_eq_abs, sq_abs]

theorem norm_proj {i j : Fin d} (hij : i ≠ j) (x : Space d) : ‖proj i j x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Frame.norm_sq, sq_norm]
  change (x i)^2 + (x j)^2 ≤ _
  rw [← Finset.sum_pair (f := fun k => (x k)^2) hij]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => sq_nonneg _)

def average (σ : Equiv.Perm (Fin d)) (a : Fin d → Space 2) : Space d :=
  Dim.vec (fun i => (a i 0 + a (σ.symm i) 1) / 2)

theorem sq_average (σ : Equiv.Perm (Fin d)) (v : Fin d → Space 2) :
    2 * ‖average σ v‖^2 ≤ ∑ i, ‖v i‖^2 := by
  rw [sq_norm, Finset.mul_sum]
  calc
    _ ≤ ∑ i, ((v i 0)^2 + (v (σ.symm i) 1)^2) := by
      apply Finset.sum_le_sum
      intro i _
      change 2 * ((v i 0 + v (σ.symm i) 1) / 2)^2 ≤ _
      nlinarith only [sq_nonneg (v i 0 - v (σ.symm i) 1)]
    _ = _ := by
      simp only [Frame.norm_sq, Finset.sum_add_distrib]
      rw [Equiv.sum_comp σ.symm (fun i => (v i 1)^2)]

theorem residual (σ : Equiv.Perm (Fin d)) (x : Space d) (a b : Fin d → Space 2) (t : ℝ) :
    x - (average σ a + t • average σ b) =
      average σ (fun i => proj i (σ i) x - (a i + t • b i)) := by
  apply PiLp.ext
  intro i
  change x i - ((a i 0 + a (σ.symm i) 1)/2 + t*((b i 0 + b (σ.symm i) 1)/2)) =
    (x i - (a i 0 + t*b i 0) + (x (σ (σ.symm i)) - (a (σ.symm i) 1 + t*b (σ.symm i) 1))) / 2
  rw [σ.apply_symm_apply]
  ring

end Pairs

open Pairs

/-- A dimension transfer inequality from any planar bound. -/
theorem good_pairs {d : ℕ} (hd : 2 ≤ d) {C : ℝ} (hC : 0 ≤ C) (h : Good 2 C) :
    Good d (C * Real.sqrt ((d : ℝ)/2)) := by
  intro f δ hδ hc hD
  let σ := finRotate d
  have hfit (i : Fin d) : Fit (Set.Icc 0 1) (proj i (σ i) ∘ f) (C * δ) :=
    h _ _ hδ ((proj i (σ i)).continuous_of_finiteDimensional.comp_continuousOn hc)
      (hD.contract (proj i (σ i)) (norm_proj (rotate_ne hd i)))
  choose a b hab using hfit
  refine ⟨average σ a, average σ b, fun t ht => ?_⟩
  rw [Pairs.residual]
  let v := fun i => proj i (σ i) (f t) - (a i + t • b i)
  have bound : 2 * ‖average σ v‖^2 ≤ (d : ℝ) * (C*δ)^2 := by
    calc
      _ ≤ ∑ i, ‖v i‖^2 := sq_average σ v
      _ ≤ ∑ _i : Fin d, (C*δ)^2 := Finset.sum_le_sum fun i _ =>
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC hδ)).mpr (hab i t ht)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  change ‖average σ v‖^2 ≤ _
  linarith only [bound]

theorem good_space_upper : Good 3 0.781 := by
  intro f δ hδ hc hD
  obtain ⟨a,b,hab⟩ := good_pairs (d:=3) (by norm_num) (by norm_num) good_plane_upper
    f δ hδ hc hD
  have hl : 0.636898 * Real.sqrt ((↑(3 : ℕ) : ℝ) / 2) ≤ 0.781 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    norm_num
  exact ⟨a,b,fun t ht => (hab t ht).trans (mul_le_mul_of_nonneg_right hl hδ)⟩

end Sharp
