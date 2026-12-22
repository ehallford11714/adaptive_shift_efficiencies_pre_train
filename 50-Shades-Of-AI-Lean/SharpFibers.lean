import SharpBasic

/-!
# Approximate factorization through a coordinate map

The best uniform error for a real observable is controlled exactly by the
oscillation inside each fiber. A single midpoint rule works at every feasible
tolerance, even for infinite fibers with unattained extrema. The map need not
be onto. Values assigned to unused coordinates never enter the estimates.
-/

set_option autoImplicit false

namespace Shading

variable {X A Y : Type*} {p : X → A} {ε : ℝ}

/-- Every approximation through `p` gives the diameter obstruction, in any
pseudometric target. -/
theorem fiber_dist_le [PseudoMetricSpace Y] {q : X → Y} {T : A → Y}
    (h : ∀ x, dist (q x) (T (p x)) ≤ ε) {x y : X} (hxy : p x = p y) :
    dist (q x) (q y) ≤ 2 * ε := by
  calc
    dist (q x) (q y) ≤ dist (q x) (T (p x)) + dist (T (p x)) (q y) :=
      dist_triangle _ _ _
    _ ≤ ε + ε := add_le_add (h x) (by rw [hxy, dist_comm]; exact h y)
    _ = 2 * ε := (two_mul ε).symm

/-- The values of the real observable at coordinates equal to `a`. -/
def fiberValues (p : X → A) (q : X → ℝ) (a : A) : Set ℝ :=
  {r | ∃ x, p x = a ∧ q x = r}

/-- A common choice for all feasible tolerances. -/
noncomputable def fiberMidpoint (p : X → A) (q : X → ℝ) (a : A) : ℝ :=
  (sInf (fiberValues p q a) + sSup (fiberValues p q a)) / 2

variable {q : X → ℝ}

/-- Every occupied fiber of diameter at most `2 ε` lies in the closed
`ε`-interval centered on the midpoint of its infimum and supremum. -/
theorem fiber_midpoint_error
    (h : ∀ x y, p x = p y → |q x - q y| ≤ 2 * ε) (x : X) :
    |q x - fiberMidpoint p q (p x)| ≤ ε := by
  let S := fiberValues p q (p x)
  have hx : q x ∈ S := ⟨x, rfl, rfl⟩
  have hn : S.Nonempty := ⟨_, hx⟩
  have hgap : ∀ u ∈ S, ∀ v ∈ S, u - v ≤ 2 * ε := by
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    exact (abs_sub_le_iff.mp (h i j (hi.trans hj.symm))).1
  have h₁ : sInf S ≤ q x := csInf_le
    ⟨q x - 2 * ε, fun v hv => by linarith [hgap _ hx v hv]⟩ hx
  have h₂ : q x ≤ sSup S := le_csSup
    ⟨q x + 2 * ε, fun u hu => by linarith [hgap u hu _ hx]⟩ hx
  have h₃ : sSup S ≤ sInf S + 2 * ε := by
    apply csSup_le hn
    intro u hu
    apply (sub_le_iff_le_add).mp
    apply le_csInf hn
    intro v hv
    linarith [hgap u hu v hv]
  change |q x - (sInf S + sSup S) / 2| ≤ ε
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform approximation through the coordinate map is equivalent to a
fiberwise oscillation bound. This equivalence also holds on an empty domain. -/
theorem factor_real_iff (p : X → A) (q : X → ℝ) (ε : ℝ) :
    (∃ T : A → ℝ, ∀ x, |q x - T (p x)| ≤ ε) ↔
      ∀ x y, p x = p y → |q x - q y| ≤ 2 * ε := by
  constructor
  · rintro ⟨T,h⟩ x y hxy
    rw [← Real.dist_eq]
    exact fiber_dist_le (T := T) (fun t => by rw [Real.dist_eq]; exact h t) hxy
  · intro h
    exact ⟨fiberMidpoint p q, fiber_midpoint_error h⟩

/-- At zero tolerance, the criterion reduces to constancy on fibers. -/
theorem factor_real_exact_iff (p : X → A) (q : X → ℝ) :
    (∃ T : A → ℝ, ∀ x, q x = T (p x)) ↔ ∀ x y, p x = p y → q x = q y := by
  simpa [sub_eq_zero] using factor_real_iff p q 0

end Shading
