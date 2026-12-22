import SharpBasic

/-! Finite rational coordinate grids in Euclidean space. -/

noncomputable section
namespace Sharp

def gridInts (d L R : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun _ : Fin d => Finset.Icc (-((R : ℤ) * L)) ((R : ℤ) * L))

def gridPoint {d : ℕ} (L : ℕ) (z : Fin d → ℤ) : Space d :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i => (z i : ℝ) / L

theorem gridPoint_apply {d : ℕ} (L : ℕ) (z : Fin d → ℤ) (i : Fin d) :
    gridPoint L z i = (z i : ℝ) / L := rfl

open Classical in
def net (d L R : ℕ) : Finset (Space d) :=
  (gridInts d L R).image (gridPoint L)

theorem gridInts_spec {d L R : ℕ} {z : Fin d → ℤ} :
    z ∈ gridInts d L R ↔ ∀ i, -((R : ℤ) * L) ≤ z i ∧ z i ≤ (R : ℤ) * L := by
  simp only [gridInts, Fintype.mem_piFinset, Finset.mem_Icc]

theorem net_spec {d L R : ℕ} {x : Space d} :
    x ∈ net d L R ↔ ∃ z : Fin d → ℤ,
      (∀ i, -((R : ℤ) * L) ≤ z i ∧ z i ≤ (R : ℤ) * L) ∧
      ∀ i, x i = (z i : ℝ) / L := by
  classical
  rw [net, Finset.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, gridInts_spec.mp hz, fun _ => rfl⟩
  · rintro ⟨z, hz, hx⟩
    refine ⟨z, gridInts_spec.mpr hz, ?_⟩
    ext i
    exact (hx i).symm

private theorem grid_bound {d L : ℕ} {v : Space d}
    (h : ∀ i, ‖v i‖ ≤ 1 / (L : ℝ)) : ‖v‖ ≤ d / (L : ℝ) := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  calc
    ∑ i, ‖v i‖^2 ≤ ∑ _i : Fin d, (1 / (L : ℝ))^2 := by
      exact Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2)
    _ = d * (1 / (L : ℝ))^2 := by simp
    _ ≤ (d : ℝ)^2 * (1 / (L : ℝ))^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) d
    _ = (d / (L : ℝ))^2 := by ring

theorem net_approx {d L R : ℕ} (hL : 0 < L) {x : Space d} (hx : ‖x‖ ≤ R) :
    ∃ y ∈ net d L R, ‖x - y‖ ≤ (d : ℝ) / L := by
  let z : Fin d → ℤ := fun i => ⌊x i * (L : ℝ)⌋
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  refine ⟨gridPoint L z, net_spec.mpr ⟨z, ?_, fun _ => rfl⟩, grid_bound ?_⟩
  · intro i
    have h : |x i| ≤ R := by
      rw [← Real.norm_eq_abs]
      exact le_trans (PiLp.norm_apply_le x i) hx
    obtain ⟨hn, hp⟩ := abs_le.mp h
    constructor
    · apply Int.le_floor.mpr
      push_cast
      rw [← neg_mul]
      exact mul_le_mul_of_nonneg_right hn hL'.le
    · have ht : (z i : ℝ) ≤ (R : ℝ) * L :=
        le_trans (Int.floor_le _) (mul_le_mul_of_nonneg_right hp hL'.le)
      exact_mod_cast ht
  · intro i
    change ‖x i - (z i : ℝ) / L‖ ≤ 1 / (L : ℝ)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hL').mpr
      (show (z i : ℝ) ≤ x i * L from Int.floor_le _)))]
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hL', add_comm]
    exact (Int.lt_floor_add_one _).le


/-- Approximate an admissible affine fit on [0, 1] by a grid line.
    Two separated observations control the size of both coefficients. -/
theorem net_line {d L : ℕ} {r h : ℝ} {s : Set ℝ} {f : ℝ → Space d}
    (hL : 0 < L) (hd : (d : ℝ) / L ≤ h) (hh' : h ≤ 1/16)
    (hr : r ≤ 2) (hs : s ⊆ Set.Icc (0 : ℝ) 1)
    (hl : ∃ l ∈ s, l ≤ 1/4) (hu : ∃ u ∈ s, 3/4 ≤ u)
    (hb : ∀ x ∈ s, ‖f x‖ ≤ 2) (hfit : Fit s f r) :
    ∃ a ∈ net d L 20, ∃ b ∈ net d L 20, ‖b‖ ≤ 17 ∧
      ∀ t ∈ s, ‖f t - (a + t • b)‖ ≤ r + 2*h := by
  obtain ⟨a, b, hfit⟩ := hfit
  obtain ⟨l, hls, hl⟩ := hl
  obtain ⟨u, hus, hu⟩ := hu
  have hline (t : ℝ) (ht : t ∈ s) : ‖a + t • b‖ ≤ 4 := by
    calc
      ‖a + t • b‖ = ‖f t - (f t - (a + t • b))‖ := by rw [sub_sub_cancel]
      _ ≤ ‖f t‖ + ‖f t - (a + t • b)‖ := norm_sub_le _ _
      _ ≤ 4 := by linarith [hb t ht, hfit t ht]
  have hscale (t : ℝ) (ht : t ∈ s) (v : Space d) : ‖t • v‖ ≤ ‖v‖ := by
    obtain ⟨ht0, ht1⟩ := hs ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    exact mul_le_of_le_one_left (norm_nonneg _) ht1
  have hb16 : ‖b‖ ≤ 16 := by
    have hδ : (u-l) * ‖b‖ ≤ 8 := by
      calc
        (u-l) * ‖b‖ = ‖(u-l) • b‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ u-l by linarith)]
        _ = ‖(a + u • b) - (a + l • b)‖ := by rw [sub_smul, add_sub_add_left_eq_sub]
        _ ≤ ‖a + u • b‖ + ‖a + l • b‖ := norm_sub_le _ _
        _ ≤ 8 := by linarith [hline l hls, hline u hus]
    have hsep : (1 : ℝ)/2 ≤ u-l := by linarith
    linarith [mul_le_mul_of_nonneg_right hsep (norm_nonneg b)]
  have ha20 : ‖a‖ ≤ ((20 : ℕ) : ℝ) := by
    calc
      ‖a‖ = ‖a + l • b - l • b‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖a + l • b‖ + ‖l • b‖ := norm_sub_le _ _
      _ ≤ _ := by norm_num; linarith [hline l hls, hscale l hls b]
  have hb20 : ‖b‖ ≤ ((20 : ℕ) : ℝ) := by norm_num; linarith
  obtain ⟨a', ha', da⟩ := net_approx hL ha20
  obtain ⟨b', hb', db⟩ := net_approx hL hb20
  refine ⟨a', ha', b', hb', ?_, ?_⟩
  · calc
      ‖b'‖ = ‖b - (b - b')‖ := by rw [sub_sub_cancel]
      _ ≤ ‖b‖ + ‖b - b'‖ := norm_sub_le _ _
      _ ≤ 17 := by linarith
  · intro t ht
    calc
      ‖f t - (a' + t • b')‖ =
          ‖(f t - (a + t • b)) + ((a - a') + t • (b - b'))‖ := by
        rw [smul_sub]
        congr 1
        abel
      _ ≤ ‖f t - (a + t • b)‖ + ‖(a - a') + t • (b - b')‖ := norm_add_le _ _
      _ ≤ r + 2*h := by
        linarith [hfit t ht, hscale t ht (b - b'), norm_add_le (a - a') (t • (b - b'))]

end Sharp
