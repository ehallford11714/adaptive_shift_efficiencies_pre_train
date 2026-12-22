import SharpBasic
import Mathlib.Tactic.LinearCombination

/-!
A four-knot planar obstruction with exact radical coordinates.

The residual vectors have unit length. The positive weights (d,a,a,d)
annihilate the constant and linear terms, so every affine line has
maximum error at least one. All four chord lengths are the same.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Sharp
namespace Plane

def q : ℝ := Real.sqrt 73
def m : ℝ := Real.sqrt (22 - 2*q)
def a : ℝ := (5+q)*m/32
def d : ℝ := (1+q)*m/48
def c : ℝ := (q-3)/16
def e : ℝ := (q+13)/24
def k : ℝ := (q-3)/8
def u : ℝ := (11-q)/6
def δ : ℝ := Real.sqrt ((827-73*q)/72)

theorem q2 : q^2 = 73 := Real.sq_sqrt (by norm_num)
theorem q8 : 8 < q := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
theorem q9 : q < 9 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
theorem m2 : m^2 = 22 - 2*q := Real.sq_sqrt (by linarith [q9])
theorem mpos : 0 < m := Real.sqrt_pos_of_pos (by linarith [q9])
theorem apos : 0 < a := by
  unfold a
  exact div_pos (mul_pos (by linarith [q8]) mpos) (by norm_num)
theorem dpos : 0 < d := by
  unfold d
  exact div_pos (mul_pos (by linarith [q8]) mpos) (by norm_num)
theorem δ2 : δ^2 = (827-73*q)/72 := Real.sq_sqrt (by linarith [q9])
theorem δpos : 0 < δ := Real.sqrt_pos_of_pos (by linarith [q9])
theorem upos : 0 < u := by unfold u; linarith [q9]
theorem uhalf : u < 1-u := by unfold u; linarith [q8]

theorem first : a^2 + c^2 = 1 := by
  unfold a c
  linear_combination (3/512 - q/512) * q2 + (q^2/1024 + 5*q/512 + 25/1024) * m2

theorem second : d^2 + e^2 = 1 := by
  unfold d e
  linear_combination (11/1152 - q/1152) * q2 + (q^2/2304 + q/1152 + 1/2304) * m2

theorem balance : d*c = (1-2*u)*a*e := by
  unfold a c d e u
  linear_combination (-m*q/2304 - 7*m/2304) * q2

theorem long_chord : (a+d)^2 + (e + (1-2*u)*c)^2 = δ^2 := by
  rw [δ2]
  unfold a c d e u
  linear_combination (q^2/2304 - 61*q/4608 + 613/4608) * q2 +
    (25*q^2/9216 + 85*q/4608 + 289/9216) * m2

theorem short_chord : ((1-k)*(a+d))^2 + ((1+k)*e + (1-k)*c)^2 = δ^2 := by
  rw [δ2]
  unfold a c d e k
  linear_combination (-25*q^3/294912 + 73*q^2/32768 - 5891*q/294912 + 41107/294912) * q2 +
    (25*q^4/589824 - 95*q^3/147456 - 71*q^2/98304 + 3553*q/147456 + 34969/589824) * m2

theorem ratio : u/(1-u) = k := by
  apply (div_eq_iff (by linarith [upos, uhalf] : 1-u ≠ 0)).2
  unfold u k
  linear_combination (-1/48) * q2

theorem ratio' : (1-u-u)/(1-u) = 1-k := by
  rw [← ratio, sub_div, div_self (by linarith [upos, uhalf] : 1-u ≠ 0)]

theorem δ_inverse : (Real.sqrt (827 + 73*q)/64)*δ = 1 := by
  have sq : ((Real.sqrt (827 + 73*q)/64)*δ)^2 = (1:ℝ)^2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by linarith [q8]), δ2]
    linear_combination (-5329/294912) * q2
  exact (sq_eq_sq₀ (mul_nonneg (by positivity) δpos.le) (by norm_num)).mp sq

def v (x y : ℝ) : Space 2 := !₂[x,y]

theorem coord0 (x y : ℝ) : v x y 0 = x := rfl
theorem coord1 (x y : ℝ) : v x y 1 = y := rfl

theorem normSq (p : Space 2) : ‖p‖^2 = (p 0)^2 + (p 1)^2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, Real.sq_sqrt (by positivity)]

def f (x : ℝ) : Space 2 :=
  if x = 0 then v a c else
  if x = u then v (-d) (-e) else
  if x = 1-u then v (-d) e else v a (-c)

theorem f0 : f 0 = v a c := by simp [f]
theorem f1 : f u = v (-d) (-e) := by simp [f, ne_of_gt upos]
theorem f2 : f (1-u) = v (-d) e := by
  simp [f, ne_of_gt (upos.trans uhalf), ne_of_gt uhalf]
theorem f3 : f 1 = v a (-c) := by
  simp [f, (show (1:ℝ) ≠ u by linarith [uhalf]), (show (1:ℝ) ≠ 1-u by linarith [upos])]

def knots : Finset ℝ := {0, u, 1-u, 1}

theorem card : knots.card ≤ 2*2+1 := by
  unfold knots
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (by simp))))))

theorem chords : Defect (knots : Set ℝ) f δ := by
  intro x hx y hy z hz hxy hyz
  simp only [knots, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  have hmin : 0 < y := by
    rcases hx with rfl|rfl|rfl|rfl <;> linarith only [hxy, upos, uhalf]
  have hmax : y < 1 := by
    rcases hz with rfl|rfl|rfl|rfl <;> linarith only [hyz, upos, uhalf]
  apply (sq_le_sq₀ (norm_nonneg _) δpos.le).mp
  apply le_of_eq
  rw [normSq]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases hy with rfl|rfl|rfl|rfl
  · exact False.elim (lt_irrefl _ hmin)
  · have x0 : x = 0 := by
      rcases hx with h|rfl|rfl|rfl
      · exact h
      all_goals linarith only [hxy, upos, uhalf]
    subst x
    rcases hz with rfl|rfl|rfl|rfl
    · linarith only [hyz, upos]
    · exact False.elim (lt_irrefl _ hyz)
    · simp only [sub_zero, ratio, f0, f1, f2, coord0, coord1]
      linear_combination short_chord
    · simp only [sub_zero, div_one, f0, f1, f3, coord0, coord1]
      linear_combination long_chord
  · have z1 : z = 1 := by
      rcases hz with rfl|rfl|rfl|h
      · linarith only [hyz, upos, uhalf]
      · linarith only [hyz, uhalf]
      · exact False.elim (lt_irrefl _ hyz)
      · exact h
    subst z
    rcases hx with rfl|rfl|rfl|rfl
    · simp only [sub_zero, div_one, f0, f2, f3, coord0, coord1]
      linear_combination long_chord
    · simp only [ratio', f1, f2, f3, coord0, coord1]
      linear_combination short_chord
    · exact False.elim (lt_irrefl _ hxy)
    · linarith only [hxy, upos]
  · exact False.elim (lt_irrefl _ hmax)

/-- The two vector moments eliminate the cross terms in this identity. -/
theorem weighted_identity (A B : Space 2) :
    d * ‖f 0 - (A + (0:ℝ) • B)‖^2 +
    a * ‖f u - (A + u • B)‖^2 +
    a * ‖f (1-u) - (A + (1-u) • B)‖^2 +
    d * ‖f 1 - (A + (1:ℝ) • B)‖^2 =
    2*(d+a) + (d * ‖A + (0:ℝ) • B‖^2 +
    a * ‖A + u • B‖^2 +
    a * ‖A + (1-u) • B‖^2 +
    d * ‖A + (1:ℝ) • B‖^2) := by
  simp only [normSq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    f0, f1, f2, f3, coord0, coord1]
  linear_combination 2*d*first + 2*a*second + 2*(B 1)*balance

theorem fit_lb {r : ℝ} (fit : Fit (knots : Set ℝ) f r) : 1 ≤ r := by
  obtain ⟨A, B, h⟩ := fit
  have h0 := h 0 (by simp [knots])
  have h1 := h u (by simp [knots])
  have h2 := h (1-u) (by simp [knots])
  have h3 := h 1 (by simp [knots])
  have rn : 0 ≤ r := le_trans (norm_nonneg _) h0
  apply (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1) rn).mp
  have hr0 := (sq_le_sq₀ (norm_nonneg _) rn).mpr h0
  have hr1 := (sq_le_sq₀ (norm_nonneg _) rn).mpr h1
  have hr2 := (sq_le_sq₀ (norm_nonneg _) rn).mpr h2
  have hr3 := (sq_le_sq₀ (norm_nonneg _) rn).mpr h3
  have hs := add_le_add (add_le_add (add_le_add
       (mul_le_mul_of_nonneg_left hr0 dpos.le)
       (mul_le_mul_of_nonneg_left hr1 apos.le))
       (mul_le_mul_of_nonneg_left hr2 apos.le))
       (mul_le_mul_of_nonneg_left hr3 dpos.le)
  rw [weighted_identity] at hs
  have hbase := le_trans (le_add_of_nonneg_right
    (add_nonneg (add_nonneg (add_nonneg
       (mul_nonneg dpos.le (sq_nonneg _)) (mul_nonneg apos.le (sq_nonneg _)))
       (mul_nonneg apos.le (sq_nonneg _))) (mul_nonneg dpos.le (sq_nonneg _)))) hs
  have hda := add_pos dpos apos
  apply le_of_not_gt
  intro hb
  linarith only [hbase, mul_lt_mul_of_pos_left hb hda]

end Plane

/-- A certified lower bound for the optimal constant for planar curves.
    The radical is approximately 0.59512839045456728. -/
theorem plane_lower {C : ℝ} (_hC : 0 ≤ C) (h : FiniteGood 2 C) :
    Real.sqrt (827 + 73 * Real.sqrt 73) / 64 ≤ C := by
  have hh := Plane.fit_lb (h Plane.knots Plane.f Plane.δ Plane.δpos.le Plane.card Plane.chords)
  apply le_of_not_gt
  intro hC
  exact not_lt_of_ge hh ((mul_lt_mul_of_pos_right hC Plane.δpos).trans_eq Plane.δ_inverse)

end Sharp
