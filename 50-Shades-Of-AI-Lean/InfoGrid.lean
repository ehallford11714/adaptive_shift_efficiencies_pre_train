import InfoQuantized
set_option autoImplicit false
noncomputable section
namespace ShadeInfo.Lip
variable {X A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    {K L Δ ε η : ℝ}

/-- A zero-cost path is exactly a chain of strict sublevel edges. -/
theorem quantized_binary_zero (p : X → A) (K ε : ℝ)
    (hΔ : 0 < Δ) (i j : X) :
    quantizedMatrix p K Δ ε 1 i j = 0 ↔ ConnectedAt p K (Δ - 2*ε) i j := by
  have edge (x y : X) : capacity p K Δ ε x y = 0 ↔ K * dist (p x) (p y) < Δ - 2*ε := by
    rw [capacity, Nat.floor_eq_zero, div_lt_iff₀ hΔ, one_mul]
    constructor <;> intro h <;> linarith only [h]
  have zero : quantizedMatrix p K Δ ε 1 i j = 0 ↔
      shortest (capacity p K Δ ε) i j = 0 := by unfold quantizedMatrix; omega
  rw [zero]
  clear zero
  have route (x y : X) (n : ℕ) (h : RouteCost (capacity p K Δ ε) x y n) (hn : n = 0) :
      ConnectedAt p K (Δ - 2*ε) x y := by
    induction h with
    | nil => exact Relation.ReflTransGen.refl
    | @cons a b d k _ ih =>
      exact Relation.ReflTransGen.head ((edge a b).mp (by omega)) (ih (by omega))
  constructor
  · intro h
    exact route i j _ (shortest_attained _ i j) h
  · intro h
    induction h with
    | refl => exact shortest_self _ _
    | @tail b d _ hbd ih =>
      have s := shortest_step (capacity p K Δ ε) d b i
      have swap (x y : X) : shortest (capacity p K Δ ε) y x = 0 →
          shortest (capacity p K Δ ε) x y = 0 := by
        intro hzero
        have hc := route y x _ (shortest_attained _ y x) hzero
        clear hzero
        induction hc with
        | refl => exact shortest_self _ _
        | @tail u v _ he ih' =>
          have h' := shortest_step (capacity p K Δ ε) v u y
          rw [capacity_comm p K Δ ε v u, (edge u v).mpr he, ih'] at h'
          exact Nat.eq_zero_of_le_zero h'
      rw [capacity_comm p K Δ ε d b, (edge b d).mpr hbd, swap b i ih] at s
      exact swap i d (Nat.eq_zero_of_le_zero s)

theorem shortest_scaled_lower (p : X → A) (hK : 0 ≤ K) (hΔ : 0 < Δ) (x y : X) :
    K * dist (p x) (p y) ≤ Δ * shortest (capacity p K Δ (Δ/2)) x y := by
  have step (i j : X) :
      K * dist (p i) (p j) ≤ Δ * capacity p K Δ (Δ/2) i j := by
    unfold capacity
    have t := (div_lt_iff₀ hΔ).mp
        (Nat.lt_floor_add_one ((K * dist (p i) (p j) + 2 * (Δ/2)) / Δ))
    linarith only [t]
  suffices aux : ∀ i j n, RouteCost (capacity p K Δ (Δ/2)) i j n →
      K * dist (p i) (p j) ≤ Δ * n from aux x y _ (shortest_attained _ _ _)
  intro i j n h
  induction h with
  | nil => simp
  | @cons i j k n _ ih =>
    rw [Nat.cast_add, mul_add]
    exact (mul_le_mul_of_nonneg_left (dist_triangle (p i) (p j) (p k)) hK).trans
      (by rw [mul_add]; exact add_le_add (step i j) ih)

/-- At half a quantization step of slack the resolution matrix differs
from the capped scaled distances by at most one step, uniformly. -/
theorem quantized_approx (p : X → A) (m : ℕ) (hK : 0 ≤ K) (hΔ : 0 < Δ) (x y : X) :
    min (Δ*m) (K * dist (p x) (p y)) ≤ Δ * quantizedMatrix p K Δ (Δ/2) m x y ∧
    Δ * quantizedMatrix p K Δ (Δ/2) m x y ≤ min (Δ*m) (K * dist (p x) (p y)) + Δ := by
  unfold quantizedMatrix
  rw [Nat.cast_min, mul_min_of_nonneg _ _ hΔ.le]
  refine ⟨min_le_min_left _ (shortest_scaled_lower p hK hΔ x y), ?_⟩
  rw [← min_add_add_right]
  refine min_le_min (le_add_of_nonneg_right hΔ.le) ?_
  have hh : 0 ≤ (K * dist (p x) (p y) + 2 * (Δ/2)) / Δ := by positivity
  have sub := (Nat.cast_le.mpr (shortest_le_edge (capacity p K Δ (Δ/2)) x y)).trans
    (Nat.floor_le hh)
  have bound := (le_div_iff₀ hΔ).mp sub
  linarith only [bound]

variable [Fintype X] [Nonempty X]

theorem quantized_shift_iff (p : X → A) (r : X → B) (m : ℕ)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hΔ : 0 < Δ) (hη : 0 ≤ η) :
    (∀ b : X → ℕ, (∀ z, b z ≤ m) → error p (level Δ b) K ≤ error r (level Δ b) L + η) ↔
    ∀ ε : ℝ, 0 ≤ ε → ∀ x y, quantizedMatrix r L Δ ε m x y ≤
      quantizedMatrix p K Δ (ε + η) m x y := by
  constructor
  · intro h ε hε x y
    obtain ⟨b,⟨hb,he⟩,ht⟩ := (quantized_reconstruct r m x y hL hΔ hε).1
    rw [← ht]
    exact (quantized_threshold p hb hK hΔ (add_nonneg hε hη)).mp
      ((h b hb).trans (add_le_add_right he η)) x y
  · intro h b hb
    have hε := error_nonneg r (level Δ b) hL
    apply (quantized_threshold p hb hK hΔ (add_nonneg hε hη)).mpr
    intro x y
    exact ((quantized_threshold r hb hL hΔ hε).mp le_rfl x y).trans (h _ hε x y)

end ShadeInfo.Lip
