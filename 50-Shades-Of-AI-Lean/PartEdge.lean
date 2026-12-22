import PartEnvelope

/-! The fine grid threshold includes its endpoint on finite sources. -/
set_option autoImplicit false
noncomputable section
namespace ShadeInfo.GridEnvelope
open Lip PartBounds

universe u
variable {X A : Type u} [PseudoMetricSpace A] [Fintype X] [Nonempty X]
  {K Δ η : ℝ} {m : ℕ}

/-- The upward-rounded distance column reaches the top level. Every pair
violates its Lipschitz bound by strictly less than one grid step, so the
finite maximum retains the strict inequality. -/
theorem edge_strict (p : X → A) (hK : 0 ≤ K) (hΔ : 0 < Δ) (x y : X)
    (hxy : Δ * ((m : ℝ) - 1) < K * dist (p x) (p y)) :
    Δ * ((m : ℝ) - 1) < env p K Δ m x y := by
  let d : X → ℝ := fun i => K * dist (p i) (p y)
  let b : X → ℕ := fun i => min m ⌈d i / Δ⌉₊
  have hb (i : X) : b i ≤ m := min_le_left _ _
  have htop (i : X) : level Δ b i ≤ Δ * m :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hb i)) hΔ.le
  have hsmall (i : X) (hi : b i ≠ m) : d i ≤ level Δ b i := by
    have hlt : ⌈d i / Δ⌉₊ < m := by
      by_contra! hm
      exact hi (min_eq_left hm)
    rw [level, show b i = ⌈d i / Δ⌉₊ from min_eq_right hlt.le, mul_comm]
    exact (div_le_iff₀ hΔ).mp (Nat.le_ceil _)
  have hx : b x = m := by
    by_contra hn
    have h1 : b x + 1 ≤ m := Nat.succ_le_of_lt (lt_of_le_of_ne (hb x) hn)
    have h2 : (b x : ℝ) + 1 ≤ m := by exact_mod_cast h1
    have h3 := mul_le_mul_of_nonneg_left h2 hΔ.le
    have h4 := hsmall x hn
    unfold d level at h4
    linarith only [h3, h4, hxy]
  have hy : b y = 0 := by simp [b, d]
  have hupp (i : X) : level Δ b i < d i + Δ := by
    have hd : 0 ≤ d i := mul_nonneg hK dist_nonneg
    have hmul := mul_lt_mul_of_pos_right
      (Nat.ceil_lt_add_one (div_nonneg hd hΔ.le)) hΔ
    rw [add_mul, div_mul_cancel₀ _ hΔ.ne', one_mul] at hmul
    have hbi : b i ≤ ⌈d i / Δ⌉₊ := min_le_right _ _
    rw [level, mul_comm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hbi) hΔ.le) hmul
  have hpair (i j : X) :
      level Δ b i - level Δ b j < K * dist (p i) (p j) + Δ := by
    by_cases hj : b j = m
    · have ht : level Δ b j = Δ * m := by rw [level, hj]
      have hn : 0 ≤ K * dist (p i) (p j) := mul_nonneg hK dist_nonneg
      linarith only [htop i, ht, hn, hΔ]
    · have htri : d i ≤ K * dist (p i) (p j) + d j := by
        unfold d
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) hK
      linarith only [hupp i, hsmall j hj, htri]
  have he : 2 * error p (level Δ b) K < Δ := by
    rw [error_eq_half_peak p _ hK, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0),
      peak, Finset.sup'_lt_iff]
    rintro ⟨i, j⟩ _
    change |level Δ b i - level Δ b j| - K * dist (p i) (p j) < Δ
    have hji := hpair j i
    rw [dist_comm] at hji
    rw [sub_lt_iff_lt_add, abs_lt]
    constructor <;> linarith only [hpair i j, hji]
  have hl := value_le p hK Δ hb x y
  have hn : 0 ≤ Δ * (m : ℝ) := mul_nonneg hΔ.le (Nat.cast_nonneg _)
  simp only [level, hx, hy, Nat.cast_zero, mul_zero, sub_zero, abs_of_nonneg hn] at hl he
  linarith only [hl, he]

theorem fine_regime_closed (p : X → A) (hK : 0 ≤ K) (hΔ : 0 < Δ) (hm : 2 ≤ m)
    (hη : 2 * η ≤ Δ * ((m : ℝ) - 1)) :
    alphabet p K Δ m η = chromatic (clipped p K Δ m) (2 * η) := by
  rcases lt_or_eq_of_le hη with h | h
  · exact fine_regime p hK hΔ hm h
  rw [alphabet_eq p hK hΔ (by omega : 1 ≤ m), h]
  unfold chromatic
  congr 1
  ext k
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c,fun x y hxy => hc x y ?_⟩
    exact edge_strict p hK hΔ x y (lt_of_lt_of_le hxy (min_le_right _ _))
  · rintro ⟨c,hc⟩
    exact ⟨c,fun x y hxy => hc x y (lt_of_lt_of_le hxy (upper p hK hΔ m x y))⟩

end ShadeInfo.GridEnvelope
