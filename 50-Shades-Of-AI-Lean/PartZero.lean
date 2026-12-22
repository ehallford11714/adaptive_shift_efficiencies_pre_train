import InfoGrid

/-!
# The minimum alphabet for a quantized feasibility test

The chart of scaled resolution rows realizes the quotient as a subspace
of a finite supremum norm space. A single tolerance below half a step
has the same minimum-alphabet theorem as zero tolerance. Only membership
in the specified feasibility class is required of a competing code.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.PartZero
open ShadeInfo.Lip
open scoped Classical

variable {X A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
  {K L Δ ε : ℝ} {m : ℕ}

/-- Row coordinates of the resolution matrix, in real task units. -/
def chart (p : X → A) (K Δ ε : ℝ) (m : ℕ) (i j : X) : ℝ :=
  Δ * (quantizedMatrix p K Δ ε m i j : ℝ)

/-- Count occupied symbols only. The ambient space need not be finite. -/
def occupied {Y : Type*} [Fintype X] (r : X → Y) : ℕ := (Finset.univ.image r).card

theorem occupied_mono {Y Z : Type*} [Fintype X] [Nonempty Y]
    {f : X → Y} {g : X → Z} (h : Function.FactorsThrough f g) :
    occupied f ≤ occupied g := by
  obtain ⟨e, rfl⟩ := (Function.factorsThrough_iff f).mp h
  unfold occupied
  rw [← Finset.image_image]
  exact Finset.card_image_le

variable [Fintype X] [Nonempty X]

/-- The last coordinate needed for the lower bound is the column at j. -/
theorem chart_dist (p : X → A) (m : ℕ) (hK : 0 ≤ K) (hΔ : 0 < Δ)
    (hε : 0 ≤ ε) (i j : X) :
    dist (chart p K Δ ε m i) (chart p K Δ ε m j) =
      Δ * (quantizedMatrix p K Δ ε m i j : ℝ) := by
  have hn : 0 ≤ Δ * (quantizedMatrix p K Δ ε m i j : ℝ) := by positivity
  apply le_antisymm
  · apply (dist_pi_le_iff hn).mpr
    intro y
    have hs := (quantized_threshold p (b := fun z => quantizedMatrix p K Δ ε m z y)
      (m := m) (fun _ => min_le_left _ _) hK hΔ hε).mp
      (quantized_column_feasible p m y hK hΔ hε) i j
    rw [Real.dist_eq, chart, chart, ← mul_sub, abs_mul, abs_of_pos hΔ, ← separation_cast]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs) hΔ.le
  · have he := dist_le_pi_dist (chart p K Δ ε m i) (chart p K Δ ε m j) j
    rw [Real.dist_eq, chart, chart, quantizedMatrix_self, Nat.cast_zero, mul_zero,
      sub_zero, abs_of_nonneg hn] at he
    exact he

theorem chart_eq_iff (p : X → A) (m : ℕ) (hK : 0 ≤ K) (hΔ : 0 < Δ)
    (hε : 0 ≤ ε) (i j : X) :
    chart p K Δ ε m i = chart p K Δ ε m j ↔ quantizedMatrix p K Δ ε m i j = 0 := by
  rw [← dist_eq_zero, chart_dist p m hK hΔ hε]
  simp [hΔ.ne']

/-- For at least two levels, the fibers are strict sublevel chain components. -/
theorem chart_components (p : X → A) (hm : 0 < m) (hK : 0 ≤ K) (hΔ : 0 < Δ)
    (hε : 0 ≤ ε) (i j : X) :
    chart p K Δ ε m i = chart p K Δ ε m j ↔ ConnectedAt p K (Δ - 2*ε) i j := by
  rw [chart_eq_iff p m hK hΔ hε, ← quantized_binary_zero p K ε hΔ]
  unfold quantizedMatrix
  omega

omit [Nonempty X] in
theorem occupied_chart (p : X → A) (K ε : ℝ) (m : ℕ) (hΔ : 0 < Δ) :
    occupied (chart p K Δ ε m) = occupied (quantizedMatrix p K Δ ε m) := by
  apply le_antisymm
  · apply occupied_mono
    intro i j h
    funext y
    simp only [chart, h]
  · apply occupied_mono
    intro i j h
    funext y
    have hy := congrFun h y
    simpa only [chart, mul_right_inj' hΔ.ne', Nat.cast_inj] using hy

/-- Symmetry follows from the realized distance, also at large tolerances. -/
theorem matrix_symm (p : X → A) (m : ℕ) (hK : 0 ≤ K) (hΔ : 0 < Δ)
    (hε : 0 ≤ ε) (i j : X) :
    quantizedMatrix p K Δ ε m i j = quantizedMatrix p K Δ ε m j i := by
  have h := dist_comm (chart p K Δ ε m i) (chart p K Δ ε m j)
  simpa only [chart_dist p m hK hΔ hε, mul_right_inj' hΔ.ne', Nat.cast_inj] using h

theorem occupied_columns (p : X → A) (m : ℕ) (hK : 0 ≤ K) (hΔ : 0 < Δ)
    (hε : 0 ≤ ε) :
    occupied (chart p K Δ ε m) =
      occupied (fun j i => quantizedMatrix p K Δ ε m i j) := by
  rw [occupied_chart p K ε m hΔ]
  exact congrArg occupied (funext fun i => funext fun j => matrix_symm p m hK hΔ hε i j)

/-- Equal coordinates mean agreement on every feasible task, and conversely. -/
theorem chart_eq_iff_tasks (p : X → A) (m : ℕ) (hK : 0 ≤ K) (hΔ : 0 < Δ)
    (hε : 0 ≤ ε) (i j : X) :
    chart p K Δ ε m i = chart p K Δ ε m j ↔
      ∀ b : X → ℕ, (∀ z, b z ≤ m) → error p (level Δ b) K ≤ ε → b i = b j := by
  rw [chart_eq_iff p m hK hΔ hε]
  constructor
  · intro h b hb he
    have hsep := (quantized_threshold p hb hK hΔ hε).mp he i j
    rw [h, separation] at hsep
    omega
  · intro h
    have he := h (fun z => quantizedMatrix p K Δ ε m z j)
      (fun _ => min_le_left _ _) (quantized_column_feasible p m j hK hΔ hε)
    exact he.trans (quantizedMatrix_self p K Δ ε m j)

theorem chart_capacity (p : X → A) (m : ℕ) (hK : 0 ≤ K) (hΔ : 0 < Δ)
    (hε : 0 ≤ ε) (hs : 2 * ε < Δ) (i j : X) :
    capacity (chart p K Δ ε m) 1 Δ ε i j = quantizedMatrix p K Δ ε m i j := by
  rw [capacity, one_mul, chart_dist p m hK hΔ hε, Nat.floor_eq_iff (by positivity),
    le_div_iff₀ hΔ, div_lt_iff₀ hΔ]
  constructor <;> linarith only [hε, hs]

/-- The whole yes/no test at tolerance ε is preserved. -/
theorem chart_threshold (p : X → A) {b : X → ℕ} (hb : ∀ i, b i ≤ m)
    (hK : 0 ≤ K) (hΔ : 0 < Δ) (hε : 0 ≤ ε) (hs : 2 * ε < Δ) :
    error p (level Δ b) K ≤ ε ↔ error (chart p K Δ ε m) (level Δ b) 1 ≤ ε := by
  rw [quantized_threshold p hb hK hΔ hε, quantized_edges _ b zero_le_one hΔ hε]
  simp only [chart_capacity p m hK hΔ hε hs]

/-- Even preserving only the positive answers forces refinement of the quotient. -/
theorem chart_factors (p : X → A) (r : X → B) (m : ℕ) (hK : 0 ≤ K)
    (hL : 0 ≤ L) (hΔ : 0 < Δ) (hε : 0 ≤ ε) (hs : 2 * ε < Δ)
    (ht : ∀ b : X → ℕ, (∀ i, b i ≤ m) →
      error p (level Δ b) K ≤ ε → error r (level Δ b) L ≤ ε) :
    Function.FactorsThrough (chart p K Δ ε m) r := by
  intro i j hij
  apply (chart_eq_iff p m hK hΔ hε i j).mpr
  have hcol := ht (fun z => quantizedMatrix p K Δ ε m z j)
    (fun _ => min_le_left _ _) (quantized_column_feasible p m j hK hΔ hε)
  have hbound := (quantized_edges r _ hL hΔ hε).mp hcol i j
  have hzero : capacity r L Δ ε i j = 0 := by
    rw [capacity, hij, dist_self, mul_zero, zero_add, Nat.floor_eq_zero, div_lt_iff₀ hΔ, one_mul]
    exact hs
  simpa [quantizedMatrix_self, separation, hzero] using hbound

theorem threshold_minimum (p : X → A) (r : X → B) (m : ℕ) (hK : 0 ≤ K)
    (hL : 0 ≤ L) (hΔ : 0 < Δ) (hε : 0 ≤ ε) (hs : 2 * ε < Δ)
    (ht : ∀ b : X → ℕ, (∀ i, b i ≤ m) →
      error p (level Δ b) K ≤ ε → error r (level Δ b) L ≤ ε) :
    occupied (quantizedMatrix p K Δ ε m) ≤ occupied r := by
  rw [← occupied_chart p K ε m hΔ]
  exact occupied_mono (chart_factors p r m hK hL hΔ hε hs ht)

/-- Zero-error task equivalence at unit slope on the quotient. -/
theorem chart_zero (p : X → A) {b : X → ℕ} (hb : ∀ i, b i ≤ m)
    (hK : 0 ≤ K) (hΔ : 0 < Δ) :
    error p (level Δ b) K = 0 ↔ error (chart p K Δ 0 m) (level Δ b) 1 = 0 := by
  have h := chart_threshold p hb hK hΔ le_rfl (by simpa using hΔ)
  exact ⟨fun he => le_antisymm (h.mp he.le) (error_nonneg _ _ zero_le_one),
    fun he => le_antisymm (h.mpr he.le) (error_nonneg _ _ hK)⟩

/-- The number of distinct rows is necessary for every exact-task encoding.
The chart realizes this number by occupied_chart and chart_zero. -/
theorem zero_minimum (p : X → A) (r : X → B) (m : ℕ) (hK : 0 ≤ K)
    (hL : 0 ≤ L) (hΔ : 0 < Δ)
    (ht : ∀ b : X → ℕ, (∀ i, b i ≤ m) →
      (error p (level Δ b) K = 0 ↔ error r (level Δ b) L = 0)) :
    occupied (quantizedMatrix p K Δ 0 m) ≤ occupied r := by
  apply threshold_minimum p r m hK hL hΔ le_rfl (by simpa using hΔ)
  intro b hb he
  exact ((ht b hb).mp (le_antisymm he (error_nonneg _ _ hK))).le

end ShadeInfo.PartZero
