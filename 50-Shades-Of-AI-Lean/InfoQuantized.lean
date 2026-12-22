import InfoBinary

/-!
# Quantized scalar tasks and shortest-path reconstruction

A task is a natural label b in {0,...,m} evaluated in units of Δ > 0.
Fix a tolerance ε ≥ 0. The edge capacity joining states i and j is
floor((K dist(p i,p j)+2 ε)/Δ). Shortest-path closure and truncation
at m give the greatest separation of feasible labels. Each column of
the resulting matrix is itself a feasible labeling.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.Lip

variable {X A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    {K L Δ ε : ℝ} {m : ℕ}

def level (Δ : ℝ) (b : X → ℕ) (x : X) : ℝ := Δ * (b x : ℝ)

def separation (i j : ℕ) : ℕ := (i-j) + (j-i)

theorem separation_cast (i j : ℕ) : (separation i j : ℝ) = |(i : ℝ) - (j : ℝ)| := by
  unfold separation
  rcases le_total i j with h|h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]

theorem separation_triangle (i j k : ℕ) :
    separation i k ≤ separation i j + separation j k := by
  unfold separation
  omega

def capacity (p : X → A) (K Δ ε : ℝ) (i j : X) : ℕ :=
  ⌊(K * dist (p i) (p j) + 2 * ε) / Δ⌋₊

theorem capacity_comm (p : X → A) (K Δ ε : ℝ) (i j : X) :
    capacity p K Δ ε i j = capacity p K Δ ε j i := by
  unfold capacity
  rw [dist_comm]

/-- A path in the complete directed graph, indexed by its total cost.
There is a zero-length path from every vertex to itself. -/
inductive RouteCost (c : X → X → ℕ) : X → X → ℕ → Prop where
  | nil (x : X) : RouteCost c x x 0
  | cons {x y z : X} {n : ℕ} :
      RouteCost c y z n → RouteCost c x z (c x y + n)

def shortest (c : X → X → ℕ) (i j : X) : ℕ := sInf {n | RouteCost c i j n}

theorem shortest_attained (c : X → X → ℕ) (i j : X) :
    RouteCost c i j (shortest c i j) := by
  have hs : {n | RouteCost c i j n}.Nonempty :=
    ⟨c i j + 0, RouteCost.cons (RouteCost.nil j)⟩
  exact Nat.sInf_mem hs

theorem shortest_le_route {c : X → X → ℕ} {i j : X} {n : ℕ}
    (h : RouteCost c i j n) : shortest c i j ≤ n :=
  Nat.sInf_le (s := {k | RouteCost c i j k}) h

theorem shortest_self (c : X → X → ℕ) (i : X) : shortest c i i = 0 :=
  Nat.eq_zero_of_le_zero (shortest_le_route (RouteCost.nil _))

theorem shortest_step (c : X → X → ℕ) (i j k : X) :
    shortest c i k ≤ c i j + shortest c j k :=
  shortest_le_route (RouteCost.cons (shortest_attained c j k))

theorem shortest_le_edge (c : X → X → ℕ) (i j : X) : shortest c i j ≤ c i j := by
  simpa only [shortest_self, add_zero] using shortest_step c i j j

theorem edge_bounds_imply_shortest {c : X → X → ℕ} {b : X → ℕ}
    (h : ∀ i j, separation (b i) (b j) ≤ c i j) (i j : X) :
    separation (b i) (b j) ≤ shortest c i j := by
  suffices aux : ∀ x y n, RouteCost c x y n → separation (b x) (b y) ≤ n from
    aux i j _ (shortest_attained c i j)
  intro x y n hw
  induction hw with
  | nil => simp [separation]
  | @cons a u v n _ ih =>
    exact (separation_triangle _ _ _).trans (Nat.add_le_add (h a u) ih)

/-- Integer-valued resolution matrix at the specified tolerance. -/
def quantizedMatrix (p : X → A) (K Δ ε : ℝ) (m : ℕ) (i j : X) : ℕ :=
  min m (shortest (capacity p K Δ ε) i j)

theorem quantizedMatrix_self (p : X → A) (K Δ ε : ℝ) (m : ℕ) (i : X) :
    quantizedMatrix p K Δ ε m i i = 0 := by
  simp [quantizedMatrix, shortest_self]

theorem quantized_column_edge (p : X → A) (K Δ ε : ℝ) (m : ℕ) (y i j : X) :
    separation (quantizedMatrix p K Δ ε m i y) (quantizedMatrix p K Δ ε m j y)
      ≤ capacity p K Δ ε i j := by
  have h₁ := shortest_step (capacity p K Δ ε) i j y
  have h₂ := shortest_step (capacity p K Δ ε) j i y
  rw [capacity_comm p K Δ ε j i] at h₂
  unfold quantizedMatrix separation
  omega

variable [Fintype X] [Nonempty X]

theorem quantized_edges (p : X → A) (b : X → ℕ)
    (hK : 0 ≤ K) (hΔ : 0 < Δ) (hε : 0 ≤ ε) :
    error p (level Δ b) K ≤ ε ↔
      ∀ i j, separation (b i) (b j) ≤ capacity p K Δ ε i j := by
  rw [error_le_iff p _ hK, fits_iff p _ hK]
  have step (i j : X) :
      |level Δ b i - level Δ b j| - K * dist (p i) (p j) ≤ 2 * ε ↔
        separation (b i) (b j) ≤ capacity p K Δ ε i j := by
    have hn : 0 ≤ (K * dist (p i) (p j) + 2 * ε) / Δ := by positivity
    have hh : separation (b i) (b j) ≤ capacity p K Δ ε i j ↔
        (separation (b i) (b j) : ℝ) ≤ (K * dist (p i) (p j) + 2 * ε) / Δ :=
      ⟨fun h => (Nat.cast_le.mpr h).trans (Nat.floor_le hn), fun h => Nat.le_floor h⟩
    rw [hh, separation_cast, le_div_iff₀ hΔ]
    unfold level
    rw [← mul_sub, abs_mul, abs_of_pos hΔ, mul_comm Δ]
    exact ⟨fun h => by linarith only [h], fun h => by linarith only [h]⟩
  exact ⟨fun h i j => (step i j).mp (h i j),fun h i j => (step i j).mpr (h i j)⟩

theorem quantized_threshold (p : X → A) {b : X → ℕ} (hb : ∀ x, b x ≤ m)
    (hK : 0 ≤ K) (hΔ : 0 < Δ) (hε : 0 ≤ ε) :
    error p (level Δ b) K ≤ ε ↔
      ∀ i j, separation (b i) (b j) ≤ quantizedMatrix p K Δ ε m i j := by
  rw [quantized_edges p b hK hΔ hε]
  constructor
  · intro h i j
    refine le_min ?_ (edge_bounds_imply_shortest h i j)
    have hi := hb i
    have hj := hb j
    unfold separation
    omega
  · intro h i j
    exact (h i j).trans ((min_le_right _ _).trans (shortest_le_edge _ _ _))

theorem quantized_column_feasible (p : X → A) (m : ℕ) (y : X)
    (hK : 0 ≤ K) (hΔ : 0 < Δ) (hε : 0 ≤ ε) :
    error p (level Δ (fun z => quantizedMatrix p K Δ ε m z y)) K ≤ ε :=
  (quantized_edges p _ hK hΔ hε).mpr (quantized_column_edge p K Δ ε m y)

/-- Maximal separation in integer levels, attained by the column at y. -/
theorem quantized_reconstruct (p : X → A) (m : ℕ) (x y : X)
    (hK : 0 ≤ K) (hΔ : 0 < Δ) (hε : 0 ≤ ε) :
    IsGreatest ((fun b : X → ℕ => separation (b x) (b y)) ''
      {b | (∀ z, b z ≤ m) ∧ error p (level Δ b) K ≤ ε})
      (quantizedMatrix p K Δ ε m x y) := by
  constructor
  · refine ⟨fun z => quantizedMatrix p K Δ ε m z y,
      ⟨fun _ => min_le_left _ _, quantized_column_feasible p m y hK hΔ hε⟩, ?_⟩
    simp only [quantizedMatrix_self, separation, Nat.sub_zero, Nat.zero_sub, add_zero]
  · rintro _ ⟨b,⟨hb,he⟩,rfl⟩
    exact (quantized_threshold p hb hK hΔ hε).mp he x y

theorem quantized_profile_le_iff (p : X → A) (r : X → B) (m : ℕ)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hΔ : 0 < Δ) :
    (∀ b : X → ℕ, (∀ z, b z ≤ m) → error p (level Δ b) K ≤ error r (level Δ b) L) ↔
    ∀ ε : ℝ, 0 ≤ ε → ∀ x y, quantizedMatrix r L Δ ε m x y ≤ quantizedMatrix p K Δ ε m x y := by
  constructor
  · intro h ε hε x y
    obtain ⟨b,⟨hb,he⟩,ht⟩ := (quantized_reconstruct r m x y hL hΔ hε).1
    rw [← ht]
    exact (quantized_threshold p hb hK hΔ hε).mp ((h b hb).trans he) x y
  · intro h b hb
    have hε := error_nonneg r (level Δ b) hL
    apply (quantized_threshold p hb hK hΔ hε).mpr
    intro x y
    exact ((quantized_threshold r hb hL hΔ hε).mp le_rfl x y).trans (h _ hε x y)

theorem quantized_profile_eq_iff (p : X → A) (r : X → B) (m : ℕ)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hΔ : 0 < Δ) :
    (∀ b : X → ℕ, (∀ z, b z ≤ m) → error p (level Δ b) K = error r (level Δ b) L) ↔
    ∀ ε : ℝ, 0 ≤ ε → ∀ x y, quantizedMatrix p K Δ ε m x y = quantizedMatrix r L Δ ε m x y := by
  constructor
  · intro h ε hε x y
    exact le_antisymm
      ((quantized_profile_le_iff r p m hL hK hΔ).mp (fun b hb => (h b hb).ge) ε hε x y)
      ((quantized_profile_le_iff p r m hK hL hΔ).mp (fun b hb => (h b hb).le) ε hε x y)
  · intro h b hb
    exact le_antisymm
      ((quantized_profile_le_iff p r m hK hL hΔ).mpr
        (fun ε hε x y => (h ε hε x y).ge) b hb)
      ((quantized_profile_le_iff r p m hL hK hΔ).mpr
        (fun ε hε x y => (h ε hε x y).le) b hb)

end ShadeInfo.Lip
