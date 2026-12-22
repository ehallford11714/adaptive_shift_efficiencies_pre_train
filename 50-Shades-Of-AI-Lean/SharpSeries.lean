import SharpApprox

/-!
# Exact signed binary expansions for all dimensions

The index in each coefficient depends only on bounded, finite tables.
No value of the sharp constant occurs in the coefficient definitions.
The test is intentionally exhaustive. Its size makes it impractical.
-/
noncomputable section
namespace Sharp
open Filter Topology

def scale (n : ℕ) : ℕ := 32 * 2^n
def step (n : ℕ) : ℝ := 1 / (scale n : ℝ)
def size (d n : ℕ) : ℕ := (2*d+3) * (scale n)^2

def accepts (d n j : ℕ) : Prop :=
  j ≤ 2 * scale n ∧ Grid d (size d n) (step n) ((j:ℝ) * step n)

/-- The least passing integer in the bounded interval [0,2*scale n]. -/
def index (d n : ℕ) : ℕ := sInf {j : ℕ | accepts d n j}

def approx (d n : ℕ) : ℝ := ((index d n : ℝ) - 5) * step n
def signedDigit (d n : ℕ) : ℤ := index d (n+1) - 2 * (index d n : ℤ) + 5

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity
theorem size_pos (d n : ℕ) : 0 < size d n := by
  have := scale_pos n
  unfold size
  positivity
theorem step_pos (n : ℕ) : 0 < step n := one_div_pos.mpr (by exact_mod_cast scale_pos n)
theorem scale_step (n : ℕ) : (scale n : ℝ) * step n = 1 := by
  have hn : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  unfold step
  field_simp
theorem step_geom (n : ℕ) : step n = (1/32:ℝ) * (1/2:ℝ)^n := by
  unfold step scale
  push_cast
  rw [div_pow,one_pow]
  ring
theorem step_le (n : ℕ) : step n ≤ 1/16 := by
  rw [step_geom]
  have := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1) (n := n)
  linarith
theorem step_next (n : ℕ) : step (n+1) = step n / 2 := by
  rw [step_geom,step_geom,pow_succ]; ring

theorem size_mesh (d n : ℕ) :
    ((2*d+3 : ℕ) : ℝ) / size d n = (step n)^2 := by
  unfold size step
  push_cast
  have hn : (0 : ℝ) < scale n := by exact_mod_cast scale_pos n
  have hd : (0 : ℝ) < 2*(d : ℝ)+3 := by positivity
  field_simp

theorem size_bound (d n : ℕ) : (d : ℝ) / size d n ≤ step n := by
  calc
    _ ≤ ((2*d+3 : ℕ) : ℝ) / size d n :=
      div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)
    _ = (step n)^2 := size_mesh _ _
    _ ≤ step n := by nlinarith [step_le n,step_pos n]

private def up (d n : ℕ) : ℕ := ⌈(const d + 12*step n) / step n⌉₊

private theorem up_pass (d n : ℕ) : accepts d n (up d n) := by
  have hp := step_pos n
  have hl := step_le n
  constructor
  · apply Nat.ceil_le.mpr
    apply (div_le_iff₀ hp).mpr
    push_cast
    rw [mul_assoc, scale_step]
    linarith [const_le_one d]
  · apply Grid.mono (grid_of_const (size_pos d n) (size_bound d n) hp hl)
    exact (div_le_iff₀ hp).mp (Nat.le_ceil _)

theorem index_pass (d n : ℕ) : accepts d n (index d n) :=
  Nat.sInf_mem (s := {j : ℕ | accepts d n j}) ⟨_,up_pass d n⟩

theorem index_le {d n j : ℕ} (h : accepts d n j) : index d n ≤ j :=
  Nat.sInf_le (s := {j : ℕ | accepts d n j}) h

/-- Two-sided certificate, independent of knot locations and curve regularity. -/
theorem approx_error (d n : ℕ) : |approx d n - const d| ≤ 8 * step n := by
  have hp := step_pos n
  have hk : (index d n : ℝ) ≤ (up d n : ℝ) := by exact_mod_cast index_le (up_pass d n)
  have hu : (up d n : ℝ) < (const d + 12*step n) / step n + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (add_nonneg (const_nonneg d) (by positivity)) hp.le)
  have hkt := (lt_div_iff₀ hp).mp (show (index d n : ℝ) - 1 <
    (const d + 12*step n) / step n by linarith)
  have hlo := const_le (by positivity)
    (good_of_grid (size_pos d n) (size_bound d n) hp (step_le n)
      (size_mesh d n).le (index_pass d n).2)
  unfold approx
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem geometric_error (d n : ℕ) : |approx d n - const d| ≤ (1/2:ℝ)^(n+2) := by
  have := approx_error d n
  rw [step_geom] at this
  rw [pow_add]
  linarith

theorem digit_increment (d n : ℕ) :
    (signedDigit d n : ℝ) * step (n+1) = approx d (n+1) - approx d n := by
  unfold signedDigit approx
  push_cast
  rw [step_next]
  ring

theorem digit_bound (d n : ℕ) : |signedDigit d n| ≤ 24 := by
  have h := (abs_sub_le (approx d (n+1)) (const d) (approx d n)).trans
    (add_le_add (approx_error d (n+1)) (show |const d - approx d n| ≤ 8 * step n by rw [abs_sub_comm]; exact approx_error d n))
  rw [← digit_increment, abs_mul, abs_of_pos (step_pos _)] at h
  have hk : |(signedDigit d n : ℝ)| ≤ 24 := by
    apply le_of_mul_le_mul_right _ (step_pos (n+1))
    rw [step_next] at h ⊢
    linarith
  exact_mod_cast hk

theorem approx_tendsto (d : ℕ) : Tendsto (approx d) atTop (𝓝 (const d)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h : Tendsto (fun n : ℕ => 8 * step n) atTop (𝓝 0) := by
    simp only [step_geom, ← mul_assoc]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1)).const_mul (8 * (1/32:ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => norm_nonneg _) (fun n => by rw [Real.norm_eq_abs]; exact approx_error d n)

theorem abs_summable (d : ℕ) : Summable fun n : ℕ => ‖(signedDigit d n : ℝ) * step (n+1)‖ := by
  have hs : Summable fun n : ℕ => (24/64:ℝ) * (1/2:ℝ)^n :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).mul_left _
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hs
  intro n
  rw [Real.norm_eq_abs,abs_mul, abs_of_pos (step_pos _)]
  have hv : |(signedDigit d n : ℝ)| ≤ 24 := by exact_mod_cast digit_bound d n
  apply (mul_le_mul_of_nonneg_right hv (step_pos (n+1)).le).trans
  rw [step_next,step_geom]
  exact le_of_eq (by ring)

theorem has_series (d : ℕ) :
    HasSum (fun n : ℕ => (signedDigit d n : ℝ) * step (n+1)) (const d - approx d 0) := by
  apply (hasSum_iff_tendsto_nat_of_summable_norm (abs_summable d)).mpr
  simp only [digit_increment,Finset.sum_range_sub]
  exact (approx_tendsto d).sub_const _

/-- An exact absolutely convergent signed-digit expression, for every d. -/
theorem exact_series (d : ℕ) :
    const d = ((index d 0 : ℝ) - 5) / 32 +
      ∑' n : ℕ, (signedDigit d n : ℝ) / (32 * 2^(n+1) : ℝ) := by
  have e : (fun n : ℕ => (signedDigit d n : ℝ) / (32 * 2^(n+1) : ℝ)) =
      (fun n : ℕ => (signedDigit d n : ℝ) * step (n+1)) := by
    funext n
    unfold step scale
    push_cast
    ring
  rw [e, (has_series d).tsum_eq]
  unfold approx step scale
  push_cast
  ring

end Sharp
