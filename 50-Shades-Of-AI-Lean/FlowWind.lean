import InfoEntropy
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Wind as a finite incompressible velocity model

The real velocity variables may be coefficients in an orthonormal basis.
A is any skew matrix, including one evaluated at the current state. D is
the divergence constraint and G a gradient or weighted incidence matrix.
All transpose relations use the ordinary Euclidean inner product, so
boundary terms must be absent or already included in the force. These
results concern the energy of any states satisfying the indicated finite
equations. They do not assert solvability or a continuum limit.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.Wind
open Finset

variable {I P E : Type*} [Fintype I] [Fintype P] [Fintype E]

def dot (u v : I → ℝ) : ℝ := ∑ i, u i * v i

def square (u : I → ℝ) : ℝ := ∑ i, (u i)^2

def kinetic (u : I → ℝ) : ℝ := square u / 2

def act (B : P → I → ℝ) (u : I → ℝ) (j : P) : ℝ := ∑ i, B j i * u i

def adj (B : P → I → ℝ) (p : P → ℝ) (i : I) : ℝ := ∑ j, B j i * p j

def dissipation (G : E → I → ℝ) (u : I → ℝ) : ℝ := square (act G u)

def Skew (A : I → I → ℝ) : Prop := ∀ i j, A i j = -A j i

def Free (D : P → I → ℝ) (u : I → ℝ) : Prop := ∀ j, act D u j = 0

def midpoint (u v : I → ℝ) (i : I) : ℝ := (u i + v i) / 2

def accel (A : I → I → ℝ) (D : P → I → ℝ) (G : E → I → ℝ)
    (ν : ℝ) (u : I → ℝ) (p : P → ℝ) (f : I → ℝ) (i : I) : ℝ :=
  -(act A u i) - adj D p i - ν * adj G (act G u) i + f i

/-- One implicit midpoint update. A, p and f are evaluated at this step. -/
structure Step (A : I → I → ℝ) (D : P → I → ℝ) (G : E → I → ℝ)
    (ν h : ℝ) (u v : I → ℝ) (p : P → ℝ) (f : I → ℝ) : Prop where
  skew : Skew A
  free : Free D (midpoint u v)
  update : ∀ i, v i - u i = h * accel A D G ν (midpoint u v) p f i

variable {A : I → I → ℝ} {D : P → I → ℝ} {G : E → I → ℝ}
  {ν κ h : ℝ} {u v f : I → ℝ} {p : P → ℝ}

theorem square_nonneg (u : I → ℝ) : 0 ≤ square u :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem adjoint (B : P → I → ℝ) (u : I → ℝ) (p : P → ℝ) :
    dot u (adj B p) = dot (act B u) p := by
  simp only [dot, adj, act, mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  ring

theorem skew_power (ha : Skew A) (u : I → ℝ) : dot u (act A u) = 0 := by
  have he : dot u (adj A u) = -(dot u (act A u)) := by
    simp only [dot, adj, act, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [ha j i]
    ring
  rw [adjoint] at he
  have hc : dot (act A u) u = dot u (act A u) :=
    sum_congr rfl fun _ _ => mul_comm _ _
  linarith only [he,hc]

theorem pressure_power (hd : Free D u) (p : P → ℝ) : dot u (adj D p) = 0 := by
  rw [adjoint]
  exact sum_eq_zero fun j _ => by rw [hd j,zero_mul]

theorem viscous_power (G : E → I → ℝ) (u : I → ℝ) :
    dot u (adj G (act G u)) = dissipation G u := by
  rw [adjoint]
  simp only [dot,dissipation,square,pow_two]

/-- If a differentiable velocity path has this instantaneous acceleration,
the left side is its kinetic energy derivative by the product rule. -/
theorem power (ha : Skew A) (hd : Free D u) (G : E → I → ℝ)
    (ν : ℝ) (p : P → ℝ) (f : I → ℝ) :
    dot u (accel A D G ν u p f) = dot u f - ν * dissipation G u := by
  calc
    _ = dot u f - dot u (act A u) - dot u (adj D p) -
        ν * dot u (adj G (act G u)) := by
      simp only [dot, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      unfold accel
      ring
    _ = _ := by rw [skew_power ha, pressure_power hd, viscous_power, sub_zero, sub_zero]

omit [Fintype P] in
theorem midpoint_divergence (D : P → I → ℝ) (u v : I → ℝ) (j : P) :
    act D (midpoint u v) j = (act D u j + act D v j) / 2 := by
  simp only [act, ← sum_add_distrib, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  unfold midpoint
  ring

theorem preserves_free (hs : Step A D G ν h u v p f) (hu : Free D u) : Free D v := by
  intro j
  have he := hs.free j
  rw [midpoint_divergence, hu j] at he
  linarith

theorem midpoint_balance (hs : Step A D G ν h u v p f) :
    kinetic v - kinetic u =
      h * (dot (midpoint u v) f - ν * dissipation G (midpoint u v)) := by
  rw [← power hs.skew hs.free G ν p f]
  simp only [kinetic, square, div_eq_mul_inv, sum_mul, ← sum_sub_distrib, dot, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  calc
    _ = midpoint u v i * (v i - u i) := by unfold midpoint; ring
    _ = _ := by rw [hs.update i]; ring

theorem grows_iff (hs : Step A D G ν h u v p f) (hh : 0 < h) :
    kinetic u < kinetic v ↔ ν * dissipation G (midpoint u v) < dot (midpoint u v) f := by
  rw [← sub_pos, midpoint_balance hs, mul_pos_iff_of_pos_left hh, sub_pos]

theorem unforced_decay (hs : Step A D G ν h u v p 0) (hh : 0 ≤ h) (hn : 0 ≤ ν) :
    kinetic v ≤ kinetic u := by
  have he := midpoint_balance hs
  have hz : dot (midpoint u v) 0 = 0 := by simp [dot]
  rw [hz] at he
  apply sub_nonpos.mp
  rw [he]
  exact mul_nonpos_of_nonneg_of_nonpos hh (sub_nonpos.mpr
    (mul_nonneg hn (square_nonneg _)))

theorem young (u f : I → ℝ) {a : ℝ} (ha : 0 < a) :
    dot u f ≤ a / 2 * square u + square f / (2*a) := by
  simp only [dot,square,mul_sum,div_eq_mul_inv, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  simp only [← div_eq_mul_inv]
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity : 0 < 2*a)]
  nlinarith only [sq_nonneg (a * u i - f i)]

/-- The assumed coercivity inequality excludes undamped modes at this
midpoint. In particular no periodic constant mode is silently controlled. -/
theorem forced_bound (hs : Step A D G ν h u v p f)
    (hh : 0 ≤ h) (hn : 0 < ν) (hk : 0 < κ)
    (hg : κ * square (midpoint u v) ≤ dissipation G (midpoint u v)) :
    kinetic v - kinetic u + h * ν / 2 * dissipation G (midpoint u v) ≤
      h * square f / (2 * (ν*κ)) := by
  have hy := young (midpoint u v) f (mul_pos hn hk)
  have he := mul_le_mul_of_nonneg_left hg hn.le
  have hx : dot (midpoint u v) f - ν * dissipation G (midpoint u v) +
      ν / 2 * dissipation G (midpoint u v) ≤ square f / (2 * (ν*κ)) := by
    linarith only [hy,he]
  rw [midpoint_balance hs, mul_div_assoc]
  convert mul_le_mul_of_nonneg_left hx hh using 1 <;> ring

/-- Time is continuous here, but the velocity has finitely many coordinates.
The matrix and forcing in this statement are their values at the specified
instant. They need not be constant over time. -/
theorem kinetic_derivative (U : ℝ → I → ℝ) (t : ℝ)
    (ha : Skew A) (hd : Free D (U t))
    (hdot : ∀ i, HasDerivAt (fun s => U s i) (accel A D G ν (U t) p f i) t) :
    HasDerivAt (fun s => kinetic (U s))
      (dot (U t) f - ν * dissipation G (U t)) t := by
  rw [← power ha hd G ν p f]
  have hi : ∀ i ∈ (univ : Finset I), HasDerivAt (fun s => (U s i)^2 / 2)
      (U t i * accel A D G ν (U t) p f i) t := by
    intro i _
    simp only [pow_two]
    convert ((hdot i).mul (hdot i)).div_const (2:ℝ) using 1
    ring
  have he := HasDerivAt.sum (A := fun i s => (U s i)^2 / 2)
    (A' := fun i => U t i * accel A D G ν (U t) p f i) hi
  simpa only [kinetic,square,dot,div_eq_mul_inv,sum_mul] using he

/-- The incidence realization makes boundary and edge choices explicit.
The weights here are amplitudes, so their squares are the edge conductances. -/
def incidence [DecidableEq I] (src dst : E → I) (weight : E → ℝ)
    (e : E) (i : I) : ℝ :=
  (if dst e = i then weight e else 0) - (if src e = i then weight e else 0)

theorem edge_energy [DecidableEq I] (src dst : E → I) (weight : E → ℝ) (u : I → ℝ) :
    dissipation (incidence src dst weight) u =
      ∑ e, (weight e)^2 * (u (dst e) - u (src e))^2 := by
  unfold dissipation square
  refine sum_congr rfl fun e _ => ?_
  simp [act,incidence,sub_mul,sum_sub_distrib,ite_mul]
  ring

/-- The advection matrix and wind may change at every midpoint. -/
theorem path_balance (U : ℕ → I → ℝ) (B : ℕ → I → I → ℝ)
    (pressure : ℕ → P → ℝ) (wind : ℕ → I → ℝ) (dt : ℕ → ℝ)
    (n : ℕ) (hs : ∀ t < n, Step (B t) D G ν (dt t) (U t) (U (t+1)) (pressure t) (wind t)) :
    kinetic (U n) - kinetic (U 0) =
      ∑ t ∈ range n, dt t * (dot (midpoint (U t) (U (t+1))) (wind t) -
        ν * dissipation G (midpoint (U t) (U (t+1)))) := by
  calc
    _ = ∑ t ∈ range n, (kinetic (U (t+1)) - kinetic (U t)) :=
      (sum_range_sub (fun t => kinetic (U t)) n).symm
    _ = _ := sum_congr rfl fun t ht => midpoint_balance (hs t (mem_range.mp ht))

theorem path_bound (U : ℕ → I → ℝ) (B : ℕ → I → I → ℝ)
    (pressure : ℕ → P → ℝ) (wind : ℕ → I → ℝ) (dt : ℕ → ℝ)
    (n : ℕ) (hs : ∀ t < n, Step (B t) D G ν (dt t) (U t) (U (t+1)) (pressure t) (wind t))
    (hn : 0 < ν) (hk : 0 < κ) (hh : ∀ t < n, 0 ≤ dt t)
    (hg : ∀ t < n, κ * square (midpoint (U t) (U (t+1))) ≤
      dissipation G (midpoint (U t) (U (t+1)))) :
    kinetic (U n) - kinetic (U 0) +
      (∑ t ∈ range n, dt t * ν / 2 * dissipation G (midpoint (U t) (U (t+1)))) ≤
      ∑ t ∈ range n, dt t * square (wind t) / (2 * (ν*κ)) := by
  rw [← sum_range_sub (fun t => kinetic (U t)) n, ← sum_add_distrib]
  refine sum_le_sum fun t ht => ?_
  have ht' := mem_range.mp ht
  exact forced_bound (hs t ht') (hh t ht') hn hk (hg t ht')

end ShadeInfo.Wind
