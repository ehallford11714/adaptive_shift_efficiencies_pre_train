import PartExact
set_option autoImplicit false
noncomputable section
namespace ShadeInfo.PartExact

open Lip
variable {X A : Type*} [PseudoMetricSpace A] {K Δ : ℝ} {m : ℕ}

/-- A capped, upward-rounded distance column with one endpoint pinned to the
top level. The ordinary rounding loss is at most one grid step. At the pinned
endpoint, the distance triangle controls the larger possible discrepancy. -/
theorem ceil_witness [Fintype X] [Nonempty X] (p : X → A)
    (hK : 0 ≤ K) (hΔ : 0 < Δ) (_hm : 2 ≤ m) (x z : X) (hxz : x ≠ z) :
    ∃ b : X → ℕ, (∀ w, b w ≤ m) ∧ b x = m ∧ b z = 0 ∧
      2 * error p (level Δ b) K ≤
        Δ * m - min (K * dist (p x) (p z)) (Δ * ((m : ℝ) - 1)) := by
  classical
  let d : X → ℝ := fun i => K * dist (p i) (p z)
  let b : X → ℕ := fun i => if i = x then m else min m ⌈d i / Δ⌉₊
  let E := Δ * m - min (d x) (Δ * ((m : ℝ) - 1))
  have hE : Δ ≤ E := by
    unfold E
    linarith only [min_le_right (d x) (Δ * ((m : ℝ) - 1))]
  have hb (i : X) : b i ≤ m := by
    by_cases hi : i = x <;> simp [b, hi]
  refine ⟨b, hb, by simp [b], by simp [b, hxz.symm, d], ?_⟩
  have htop (i : X) : level Δ b i ≤ Δ * m :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hb i)) hΔ.le
  have hsmall (i : X) (hi : b i ≠ m) : d i ≤ level Δ b i := by
    have hix : i ≠ x := by
      rintro rfl
      exact hi (by simp [b])
    have hlt : ⌈d i / Δ⌉₊ < m := by
      by_contra! hm
      exact hi (by simp [b, hix, min_eq_left hm])
    rw [level, show b i = ⌈d i / Δ⌉₊ by simp [b, hix, min_eq_right hlt.le], mul_comm]
    exact (div_le_iff₀ hΔ).mp (Nat.le_ceil _)
  have hupp (i : X) : level Δ b i ≤ d i + E := by
    by_cases hi : i = x
    · subst i
      unfold E
      linarith only [htop x, min_le_left (d x) (Δ * ((m : ℝ) - 1))]
    · have hd : 0 ≤ d i := mul_nonneg hK dist_nonneg
      have hceil := Nat.ceil_lt_add_one (div_nonneg hd hΔ.le)
      have hmul := mul_lt_mul_of_pos_right hceil hΔ
      rw [add_mul, div_mul_cancel₀ _ hΔ.ne', one_mul] at hmul
      have hbi : b i ≤ ⌈d i / Δ⌉₊ := by simp [b, hi]
      rw [level, mul_comm]
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hbi) hΔ.le).trans
        (hmul.le.trans (add_le_add_left hE _))
  have hpair (i j : X) :
      level Δ b i - level Δ b j ≤ K * dist (p i) (p j) + E := by
    by_cases hj : b j = m
    · have ht : level Δ b j = Δ * m := by rw [level, hj]
      have hn : 0 ≤ K * dist (p i) (p j) := mul_nonneg hK dist_nonneg
      linarith only [htop i, ht, hn, hΔ, hE]
    · have htri : d i ≤ K * dist (p i) (p j) + d j := by
        unfold d
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) hK
      linarith only [hupp i, hsmall j hj, htri]
  have he : error p (level Δ b) K ≤ E / 2 := by
    rw [error_le_iff p _ hK, fits_iff p _ hK]
    intro i j
    have hji := hpair j i
    rw [dist_comm] at hji
    rw [sub_le_iff_le_add, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), abs_le]
    constructor <;> linarith only [hpair i j, hji]
  change 2 * error p (level Δ b) K ≤ E
  rw [mul_comm]
  exact (le_div_iff₀ zero_lt_two).mp he

end ShadeInfo.PartExact
