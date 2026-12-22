import InfoResolution

/-!
# Resolution under uniform uncertainty in the task profile

For a single pair the comparison reading may be replaced by a real
two-level reading. Any path crossing its cut pays the direct capacity.
This reduces noisy recovery to the previously proved exact bound.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.Lip

variable {X A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    {K L Δ η : ℝ}

/-- A real reading which isolates one state. -/
def cutRead (x : X) (d : ℝ) (i : X) : ℝ := by
  classical
  exact if i = x then 0 else d

theorem cutRead_dist {x y : X} (hxy : x ≠ y) {d : ℝ} (hd : 0 ≤ d) :
    dist (cutRead x d x) (cutRead x d y) = d := by
  classical
  simp [cutRead, hxy.symm, Real.dist_eq, abs_of_nonneg hd]

theorem cutRead_shortest {x y : X} (hxy : x ≠ y) {d : ℝ} (hd : 0 ≤ d) (Δ ε : ℝ) :
    shortest (capacity (cutRead x d) 1 Δ ε) x y = ⌊(d+2*ε)/Δ⌋₊ := by
  classical
  let w := ⌊(d+2*ε)/Δ⌋₊
  let b : X → ℕ := fun i => if i = x then 0 else w
  apply le_antisymm
  · have h := shortest_le_edge (capacity (cutRead x d) 1 Δ ε) x y
    simpa only [capacity, cutRead_dist hxy hd, one_mul] using h
  · have hb (i j : X) :
        separation (b i) (b j) ≤ capacity (cutRead x d) 1 Δ ε i j := by
      by_cases hi : i = x <;> by_cases hj : j = x <;>
        simp [b, hi, hj, separation, capacity, cutRead, Real.dist_eq, w, abs_of_nonneg hd]
    simpa only [b, if_pos rfl, if_neg hxy.symm, separation,
      Nat.zero_sub, Nat.sub_zero, zero_add] using edge_bounds_imply_shortest hb x y

variable [Fintype X] [Nonempty X]

theorem noisy_direction (p : X → A) (r : X → B) (m : ℕ)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hΔ : 0 < Δ) (hη : 0 ≤ η)
    (hn : 2 ≤ Fintype.card X)
    (he : ∀ b : X → ℕ, (∀ z, b z ≤ m) → error r (level Δ b) L ≤ error p (level Δ b) K + η)
    (x y : X) :
    min (Δ*m) (K * dist (p x) (p y)) - min (Δ*m) (L * dist (r x) (r y)) ≤
      Δ * ((Fintype.card X : ℝ)-2) / ((Fintype.card X : ℝ)-1) + 2*η := by
  by_cases hxy : x = y
  · subst y
    have hn' : (2:ℝ) ≤ Fintype.card X := by exact_mod_cast hn
    have h₂ := sub_nonneg.mpr hn'
    have h₁ : 0 < (Fintype.card X : ℝ)-1 := by linarith only [hn']
    simp only [dist_self, mul_zero, sub_self]
    positivity
  let d := L * dist (r x) (r y)
  let d' := d + 2*η
  have hd' : 0 ≤ d' := add_nonneg (mul_nonneg hL dist_nonneg) (by positivity)
  have hshift := (quantized_shift_iff r p m hL hK hΔ hη).mp he
  have hb (ε : ℝ) (hε : 0 ≤ ε) :
      quantizedMatrix p K Δ ε m x y ≤ quantizedMatrix (cutRead x d') 1 Δ ε m x y := by
    apply (hshift ε hε x y).trans
    unfold quantizedMatrix
    rw [cutRead_shortest hxy hd']
    apply min_le_min_left
    have hc := shortest_le_edge (capacity r L Δ (ε+η)) x y
    unfold capacity at hc
    rw [show d' + 2*ε = L * dist (r x) (r y) + 2*(ε+η) by unfold d' d; ring]
    exact hc
  have ha := resolution_one_pair p (cutRead x d') m hK zero_le_one hΔ hn x y hb
  rw [cutRead_dist hxy hd', one_mul] at ha
  have hmin : min (Δ*m) d' ≤ min (Δ*m) d + 2*η := by
    rw [← min_add_add_right]
    exact min_le_min (le_add_of_nonneg_right (by positivity)) le_rfl
  unfold d at hmin
  linarith only [ha,hmin]

theorem noisy_resolution (p : X → A) (r : X → B) (m : ℕ)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hΔ : 0 < Δ) (hη : 0 ≤ η)
    (hn : 2 ≤ Fintype.card X)
    (he : ∀ b : X → ℕ, (∀ z, b z ≤ m) → |error p (level Δ b) K - error r (level Δ b) L| ≤ η)
    (x y : X) :
    |min (Δ*m) (K * dist (p x) (p y)) - min (Δ*m) (L * dist (r x) (r y))| ≤
      Δ * ((Fintype.card X : ℝ)-2) / ((Fintype.card X : ℝ)-1) + 2*η := by
  apply abs_sub_le_iff.mpr
  exact ⟨noisy_direction p r m hK hL hΔ hη hn
      (fun b hb => by linarith only [(abs_sub_le_iff.mp (he b hb)).2]) x y,
    noisy_direction r p m hL hK hΔ hη hn
      (fun b hb => by linarith only [(abs_sub_le_iff.mp (he b hb)).1]) x y⟩

end ShadeInfo.Lip
