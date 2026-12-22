import SharpSeries
import SharpPlane
import SharpSpace
import SharpPairs
import SharpValues

/-! A common statement of the bounds on the least admissible constants.
The two lower witnesses do not assert global optimality. -/
noncomputable section
namespace Sharp
open Filter Topology

theorem sharp_one : const 1 = 1/2 :=
  le_antisymm (const_le (by norm_num) good_half)
    (half_le_good (by decide) (const_nonneg 1) (good_const 1))

theorem const_mono : Monotone const :=
  fun _ d h => const_le (const_nonneg d) (good_mono_dim h (good_const d))

theorem const_plane :
    Real.sqrt (827 + 73 * Real.sqrt 73) / 64 ≤ const 2 ∧ const 2 ≤ 0.636898 :=
  ⟨plane_lower (const_nonneg 2) (finite_of_good (const_nonneg 2) (good_const 2)),
    const_le (by norm_num) good_plane_upper⟩

theorem const_space : 0.6370377 ≤ const 3 ∧ const 3 ≤ 0.781 :=
  ⟨space_lower (const_nonneg 3) (finite_of_good (const_nonneg 3) (good_const 3)),
    const_le (by norm_num) good_space_upper⟩

theorem strict_gaps : const 1 < const 2 ∧ const 2 < const 3 := by
  refine ⟨?_, lt_of_le_of_lt const_plane.2 (lt_of_lt_of_le (by norm_num) const_space.1)⟩
  rw [sharp_one]
  apply lt_of_lt_of_le _ const_plane.1
  have hx : (8:ℝ) < Real.sqrt 73 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 73 by norm_num), Real.sqrt_nonneg 73]
  have hp : (0:ℝ) ≤ 827 + 73 * Real.sqrt 73 := by positivity
  nlinarith [Real.sq_sqrt hp, Real.sqrt_nonneg (827 + 73 * Real.sqrt 73)]

theorem dimension_limit : Tendsto const atTop (𝓝 (⨆ d, const d)) :=
  tendsto_atTop_ciSup const_mono ⟨1, by rintro _ ⟨d, rfl⟩; exact const_le_one d⟩

theorem plane_series : const 2 = ((index 2 0 : ℝ) - 5) / 32 +
    ∑' n : ℕ, (signedDigit 2 n : ℝ) / (32 * 2^(n+1) : ℝ) := exact_series 2

theorem space_series : const 3 = ((index 3 0 : ℝ) - 5) / 32 +
    ∑' n : ℕ, (signedDigit 3 n : ℝ) / (32 * 2^(n+1) : ℝ) := exact_series 3

end Sharp
