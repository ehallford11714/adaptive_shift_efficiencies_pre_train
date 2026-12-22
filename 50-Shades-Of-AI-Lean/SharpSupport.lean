import SharpFrame

/-!
# Support bound for the planar frame

After a quarter turn, both coordinates of the test vector are nonnegative.
Its projections along the quarter polygon rise to a vertex and then fall.
The absolute increments telescope on either side of that vertex.
-/

set_option autoImplicit false
noncomputable section
namespace Sharp.Frame

private def projection (x y : ℝ) (i : ℕ) : ℝ := x * X i + y * Y i

private theorem change (x y : ℝ) (i : ℕ) :
    x * a i - y * b i = projection x y (i+1) - projection x y i := by
  unfold a b projection
  ring

/-- A discrete concave sequence has total variation twice its peak
    minus its two endpoint values. -/
private theorem variation {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) (hn : n ≤ 16) :
    ∃ m ≤ n, (∑ i ∈ Finset.range n, |x*a i - y*b i|) =
      2*projection x y m - projection x y 0 - projection x y n ∧
      (m = n ∨ (n < 16 → x*a n - y*b n ≤ 0)) := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, ?_, Or.inl rfl⟩
    rw [Finset.sum_range_zero]
    ring
  | succ n ih =>
    obtain ⟨m,hm,he,hs⟩ := ih (by omega)
    rw [Finset.sum_range_succ, he]
    rcases le_or_gt (x*a n - y*b n) 0 with hd | hd
    · refine ⟨m, by omega, ?_, Or.inr ?_⟩
      · rw [abs_of_nonpos hd, change]
        ring
      · intro h
        obtain ⟨ha,hb⟩ := step n (by omega)
        linarith only [hd, mul_le_mul_of_nonneg_left ha hx, mul_le_mul_of_nonneg_left hb hy]
    · have hmn : m = n := hs.resolve_right (fun h => (not_le.mpr hd) (h (by omega)))
      subst m
      refine ⟨n+1, le_rfl, ?_, Or.inl rfl⟩
      rw [abs_of_pos hd, change]
      ring

private theorem project_bound (x y : ℝ) (m : ℕ) (hm : m ≤ 16) :
    projection x y m ≤ 1000000 * Real.sqrt (x^2+y^2) := by
  have hh : (projection x y m)^2 ≤ (1000000 * Real.sqrt (x^2+y^2))^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    unfold projection
    nlinarith only [sq_nonneg (x*Y m - y*X m),
      mul_le_mul_of_nonneg_right (inside m hm) (show 0 ≤ x^2+y^2 by positivity)]
  have h := sq_le_sq.mp hh
  rw [abs_of_nonneg (show 0 ≤ 1000000 * Real.sqrt (x^2+y^2) by positivity)] at h
  exact le_trans (le_abs_self _) h

private theorem other_sum {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∑ i ∈ Finset.range 16, |x*b i + y*a i|) = projection x y 0 + projection x y 16 := by
  calc
    _ = ∑ i ∈ Finset.range 16, ((y*X (i+1)-x*Y (i+1)) - (y*X i-x*Y i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨ha,hb,_⟩ := bounds (Finset.mem_range.mp hi)
      rw [abs_of_nonneg (add_nonneg (mul_nonneg hx hb) (mul_nonneg hy ha))]
      unfold a b
      ring
    _ = (y*X 16-x*Y 16) - (y*X 0-x*Y 0) :=
      Finset.sum_range_sub (fun i => y * X i - x * Y i) 16
    _ = _ := by
      norm_num [projection, X, Y, nodes]

private def variationSum (x y : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 16, (|x*a i - y*b i| + |x*b i + y*a i|)

private theorem quadrant {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    variationSum x y ≤ 2*1000000*Real.sqrt (x^2+y^2) := by
  obtain ⟨m,hm,h,_⟩ := variation hx hy 16 le_rfl
  unfold variationSum
  rw [Finset.sum_add_distrib, h, other_sum hx hy]
  linarith only [project_bound x y m hm]

private theorem turn (x y : ℝ) : variationSum x y = variationSum (-y) x := by
  unfold variationSum
  apply Finset.sum_congr rfl
  intro i _
  rw [show -y * a i - x * b i = -(x*b i + y*a i) by ring,
    show -y * b i + x * a i = x*a i - y*b i by ring, abs_neg, add_comm]

theorem support (x y : ℝ) :
    (∑ i ∈ Finset.range 16, (|x*a i - y*b i| + |x*b i + y*a i|)) ≤
      2*1000000*Real.sqrt (x^2+y^2) := by
  change variationSum x y ≤ _
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · exact quadrant hx hy
  · rw [turn]
    simpa only [neg_sq, add_comm (y^2)] using quadrant (neg_nonneg.mpr hy) hx
  · rw [← neg_neg x, ← turn y (-x)]
    simpa only [neg_sq, add_comm (y^2)] using quadrant hy (neg_nonneg.mpr hx)
  · rw [turn, turn]
    simpa only [neg_sq] using quadrant (neg_nonneg.mpr hx) (neg_nonneg.mpr hy)

end Sharp.Frame
