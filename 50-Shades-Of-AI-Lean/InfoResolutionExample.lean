import InfoQuantized

/-!
# Exact nonidentifiability at fixed task resolution

The n+2 states are a chain of n+1 points of spacing a = 1/(n+1),
followed by one endpoint at m. Truncating distances to m-1+a preserves
every error at the m+1 integer task levels, although the endpoint
distance decreases by 1-a.
-/
set_option autoImplicit false
noncomputable section
namespace ShadeInfo.Resolution
open ShadeInfo.Lip

/-- Capped distance coordinates in the finite supremum norm. -/
def truncated {X : Type*} (p : X → ℝ) (c : ℝ) (i j : X) : ℝ :=
  min (dist (p i) (p j)) c

theorem truncated_dist {X : Type*} [Fintype X] (p : X → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (i j : X) :
    dist (truncated p c i) (truncated p c j) = min (dist (p i) (p j)) c := by
  apply le_antisymm
  · refine (dist_pi_le_iff (le_min dist_nonneg hc)).mpr ?_
    intro k
    have dir (u v : X) : truncated p c u k - truncated p c v k ≤
        min (dist (p u) (p v)) c := by
      unfold truncated
      have h : 0 ≤ min (dist (p v) (p k)) c := le_min dist_nonneg hc
      have ht := dist_triangle (p u) (p v) (p k)
      have h₁ := min_le_left (dist (p u) (p k)) c
      have h₂ := min_le_right (dist (p u) (p k)) c
      apply le_min
      · rcases le_total (dist (p v) (p k)) c with hv|hv
        · rw [min_eq_left hv]
          linarith
        · rw [min_eq_right hv]
          linarith [dist_nonneg (x := p u) (y := p v)]
      · linarith
    rw [Real.dist_eq]
    exact abs_sub_le_iff.mpr ⟨dir i j, by rw [dist_comm]; exact dir j i⟩
  · have h := dist_le_pi_dist (truncated p c i) (truncated p c j) j
    rw [Real.dist_eq, truncated, truncated, dist_self, min_eq_left hc, sub_zero,
      abs_of_nonneg (le_min dist_nonneg hc)] at h
    exact h

abbrev States (n : ℕ) := Option (Fin (n+1))

def step (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)
def cap (n m : ℕ) : ℝ := (m : ℝ) - 1 + step n
def p (n m : ℕ) : States n → ℝ
  | none => m
  | some i => i.val * step n

def r (n m : ℕ) : States n → States n → ℝ := truncated (p n m) (cap n m)

variable {n m : ℕ}

theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

theorem step_mul (n : ℕ) : ((n:ℝ)+1) * step n = 1 := by
  exact mul_div_cancel₀ _ (by positivity)

theorem step_le (n : ℕ) : step n ≤ 1 := by
  nlinarith [step_mul n, step_pos n, Nat.cast_nonneg (α := ℝ) n]

theorem cap_nonneg (n : ℕ) (hm : 1 ≤ m) : 0 ≤ cap n m := by
  have h : (1:ℝ) ≤ m := by exact_mod_cast hm
  unfold cap
  linarith [step_pos n]

theorem edge_last (n : ℕ) (hm : 1 ≤ m) :
    dist (p n m (some (Fin.last n))) (p n m none) = cap n m := by
  rw [Real.dist_eq, p, p, Fin.val_last, abs_sub_comm,
    show (m:ℝ) - n * step n = cap n m by unfold cap; linarith [step_mul n],
    abs_of_nonneg (cap_nonneg n hm)]

theorem endpoints (n : ℕ) (hm : 1 ≤ m) :
    dist (p n m (some 0)) (p n m none) = m ∧
    dist (r n m (some 0)) (r n m none) = cap n m := by
  have h : dist (p n m (some 0)) (p n m none) = m := by
    simp [Real.dist_eq, p]
  refine ⟨h, ?_⟩
  rw [r, truncated_dist _ (cap_nonneg n hm), h, min_eq_right]
  unfold cap
  linarith [step_le n]

theorem constant_chain (b : States n → ℕ)
    (h : step n + 2 * error (p n m) (level 1 b) 1 < 1) (i : Fin (n+1)) :
    b (some i) = b (some 0) := by
  obtain ⟨k,hk⟩ := i
  induction k with
  | zero => rfl
  | succ k ih =>
    let i : Fin (n+1) := ⟨k, by omega⟩
    let j : Fin (n+1) := ⟨k+1,hk⟩
    have hdist : dist (p n m (some j)) (p n m (some i)) = step n := by
      rw [Real.dist_eq, p, p]
      dsimp [i,j]
      push_cast
      rw [show ((k:ℝ)+1)*step n - k*step n = step n by ring,
        abs_of_pos (step_pos n)]
    have hl := pair_le (p n m) (level 1 b) zero_le_one (some j) (some i)
    simp only [hdist, level, one_mul] at hl
    have hd : (separation (b (some j)) (b (some i)) : ℝ) < 1 := by
      rw [separation_cast]
      linarith only [hl,h]
    have hn : separation (b (some j)) (b (some i)) < 1 := by exact_mod_cast hd
    have he : b (some j) = b (some i) := by unfold separation at hn; omega
    exact he.trans (ih i.isLt)


theorem cap_bound (hm : 1 ≤ m) {b : States n → ℕ} (hb : ∀ x, b x ≤ m)
    (i j : States n) :
    |level 1 b i - level 1 b j| - cap n m ≤ 2 * error (p n m) (level 1 b) 1 := by
  have hε := error_nonneg (p n m) (level 1 b) zero_le_one
  rcases lt_or_ge (step n + 2 * error (p n m) (level 1 b) 1) 1 with h|h
  · have hbase := pair_le (p n m) (level 1 b) zero_le_one (some (Fin.last n)) none
    rw [edge_last n hm, one_mul] at hbase
    have he (k : Fin (n+1)) : level 1 b (some k) = level 1 b (some (Fin.last n)) := by
      unfold level
      rw [constant_chain b h k, constant_chain b h (Fin.last n)]
    have hz : |(0:ℝ)| - cap n m ≤ 2 * error (p n m) (level 1 b) 1 := by
      rw [abs_zero]
      linarith [cap_nonneg n hm]
    cases i with
    | none =>
      cases j with
      | none => rw [sub_self]; exact hz
      | some j => rw [abs_sub_comm, he j]; exact hbase
    | some i =>
      cases j with
      | none => rw [he i]; exact hbase
      | some j => rw [he i, he j, sub_self]; exact hz
  · have hi : (b i:ℝ) ≤ m := by exact_mod_cast hb i
    have hj : (b j:ℝ) ≤ m := by exact_mod_cast hb j
    have hd : |(b i:ℝ) - b j| ≤ m := by
      apply abs_sub_le_iff.mpr
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (b i), Nat.cast_nonneg (α := ℝ) (b j)]
    simp only [level,one_mul,cap]
    linarith only [hd,h]

theorem profile_eq (hm : 1 ≤ m) (b : States n → ℕ) (hb : ∀ x, b x ≤ m) :
    error (p n m) (level 1 b) 1 = error (r n m) (level 1 b) 1 := by
  apply le_antisymm
  · rw [error_le_iff _ _ zero_le_one, fits_iff _ _ zero_le_one]
    intro i j
    apply le_trans _ (pair_le (r n m) (level 1 b) zero_le_one i j)
    rw [one_mul, one_mul, r, truncated_dist _ (cap_nonneg n hm)]
    exact sub_le_sub_left (min_le_left _ _) _
  · rw [error_le_iff _ _ zero_le_one, fits_iff _ _ zero_le_one]
    intro i j
    rw [one_mul, r, truncated_dist _ (cap_nonneg n hm)]
    rcases le_total (dist (p n m i) (p n m j)) (cap n m) with h|h
    · rw [min_eq_left h]
      simpa only [one_mul] using pair_le (p n m) (level 1 b) zero_le_one i j
    · rw [min_eq_right h]
      exact cap_bound hm hb i j

theorem endpoint_gap (n : ℕ) (hm : 1 ≤ m) :
    dist (p n m (some 0)) (p n m none) - dist (r n m (some 0)) (r n m none)
      = 1 - 1 / ((n : ℝ) + 1) := by
  rw [(endpoints n hm).1, (endpoints n hm).2, cap, step]
  ring

theorem equal_matrices (n : ℕ) (hm : 1 ≤ m) {ε : ℝ} (hε : 0 ≤ ε) (i j : States n) :
    quantizedMatrix (p n m) 1 1 ε m i j = quantizedMatrix (r n m) 1 1 ε m i j :=
  (quantized_profile_eq_iff _ _ m zero_le_one zero_le_one zero_lt_one).mp (profile_eq hm)
    ε hε i j


/-- The two bounded distances attain the finite resolution bound exactly at unit scale. -/
theorem attains_resolution (n : ℕ) (hm : 1 ≤ m) :
    |min (m : ℝ) (dist (p n m (some 0)) (p n m none)) -
      min (m : ℝ) (dist (r n m (some 0)) (r n m none))| =
        ((Fintype.card (States n) : ℝ)-2) / ((Fintype.card (States n) : ℝ)-1) := by
  have hh : cap n m ≤ (m : ℝ) := by unfold cap; linarith [step_le n]
  rw [(endpoints n hm).1, (endpoints n hm).2, min_self, min_eq_right hh,
    abs_of_nonneg (sub_nonneg.mpr hh)]
  have hc : (Fintype.card (States n) : ℝ) = n + 1 + (1 : ℝ) := by
    simp [States]
  rw [hc, show (n:ℝ)+1+1-2=n by ring, add_sub_cancel_right, cap, step]
  field_simp
  ring

end ShadeInfo.Resolution
