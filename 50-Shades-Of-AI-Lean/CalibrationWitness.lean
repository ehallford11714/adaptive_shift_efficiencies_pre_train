import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# A five-knot witness for three-channel affine calibration

Exact real inequalities for all ten knot chords and every unrestricted
affine fit on the five knots. See the accompanying note for the passage
to continuous curves and for the separate analytic upper bound.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace CalibrationWitness

structure V where
  x : ℝ
  y : ℝ
  z : ℝ

def sq (w : V) := w.x^2 + w.y^2 + w.z^2

def line (a b : V) (t : ℝ) : V :=
  ⟨a.x + t*b.x, a.y + t*b.y, a.z + t*b.z⟩

def err (a b : V) (t : ℝ) (v : V) : ℝ :=
  sq ⟨v.x - (line a b t).x, v.y - (line a b t).y, v.z - (line a b t).z⟩

def chord (x y z : ℝ) (p q r : V) : ℝ :=
  err p ⟨r.x-p.x, r.y-p.y, r.z-p.z⟩ ((y-x)/(z-x)) q

def u : ℝ := 64142097187 / 173124963462
def v0 : V := ⟨0.324123, 0.843126, 0.429049⟩
def v1 : V := ⟨0.388102, -0.418048, -0.821348⟩
def v2 : V := ⟨-1, 0, 0⟩
def v3 : V := ⟨0.388102, -0.418048, 0.821348⟩
def v4 : V := ⟨0.324123, 0.843126, -0.429049⟩

def lo : ℝ := 0.99999996
def hi : ℝ := 2.46416428
def ratio : ℝ := 0.6370377

theorem ordered : 0 < u ∧ u < 1/2 ∧ 1/2 < 1-u ∧ 1-u < 1 := by
  norm_num [u]

def ChordsBelow (h : ℝ) : Prop :=
  chord 0 u (1/2) v0 v1 v2 ≤ h ∧
  chord 0 u (1-u) v0 v1 v3 ≤ h ∧
  chord 0 u 1 v0 v1 v4 ≤ h ∧
  chord 0 (1/2) (1-u) v0 v2 v3 ≤ h ∧
  chord 0 (1/2) 1 v0 v2 v4 ≤ h ∧
  chord 0 (1-u) 1 v0 v3 v4 ≤ h ∧
  chord u (1/2) (1-u) v1 v2 v3 ≤ h ∧
  chord u (1/2) 1 v1 v2 v4 ≤ h ∧
  chord u (1-u) 1 v1 v3 v4 ≤ h ∧
  chord (1/2) (1-u) 1 v2 v3 v4 ≤ h

theorem ten_chords : ChordsBelow hi := by
  norm_num [ChordsBelow, chord, err, sq, line, v0, v1, v2, v3, v4, u, hi]

def FitsBelow (a b : V) (L : ℝ) : Prop :=
  err a b 0 v0 ≤ L ∧ err a b u v1 ≤ L ∧ err a b (1/2) v2 ≤ L ∧
  err a b (1-u) v3 ≤ L ∧ err a b 1 v4 ≤ L

def w0 : ℝ := 0.418048
def w1 : ℝ := 0.843126
def w2 : ℝ := 2 * (0.324123 * w0 + 0.388102 * w1)
def total := 2*w0 + 2*w1 + w2

def weighted (a b : V) :=
  w0 * err a b 0 v0 + w1 * err a b u v1 + w2 * err a b (1/2) v2 +
  w1 * err a b (1-u) v3 + w0 * err a b 1 v4

def base := w0*sq v0 + w1*sq v1 + w2*sq v2 + w1*sq v3 + w0*sq v4

def penalty (a b : V) :=
  w0*sq (line a b 0) + w1*sq (line a b u) + w2*sq (line a b (1/2)) +
  w1*sq (line a b (1-u)) + w0*sq (line a b 1)

theorem orthogonality (a b : V) : weighted a b = base + penalty a b := by
  norm_num [weighted, base, penalty, err, sq, line, u, w0, w1, w2, v0, v1, v2, v3, v4]
  ring

theorem sq_nonnegative (x : V) : 0 ≤ sq x :=
  add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

theorem every_fit (a b : V) (L : ℝ) (h : FitsBelow a b L) : lo < L := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := h
  have p : 0 ≤ w0 := by norm_num [w0]
  have q : 0 ≤ w1 := by norm_num [w1]
  have r : 0 ≤ w2 := by norm_num [w2,w0,w1]
  have w : 0 < total := by norm_num [total,w2,w0,w1]
  have bound : total * lo < base := by
    norm_num [total, lo, base, sq, v0, v1, v2, v3, v4, w2, w0, w1]
  have pen : 0 ≤ penalty a b :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg p (sq_nonnegative _)) (mul_nonneg q (sq_nonnegative _)))
      (mul_nonneg r (sq_nonnegative _))) (mul_nonneg q (sq_nonnegative _)))
      (mul_nonneg p (sq_nonnegative _))
  have le : weighted a b ≤ total * L := by
    unfold weighted total
    linarith only [mul_le_mul_of_nonneg_left h0 p, mul_le_mul_of_nonneg_left h1 q,
      mul_le_mul_of_nonneg_left h2 r, mul_le_mul_of_nonneg_left h3 q,
      mul_le_mul_of_nonneg_left h4 p]
  apply lt_of_not_ge
  intro hle
  apply (not_lt_of_ge (mul_le_mul_of_nonneg_left hle w.le))
  rw [orthogonality] at le
  exact lt_of_lt_of_le bound (le_trans (le_add_of_nonneg_right pen) le)

theorem finite_certificate :
    ChordsBelow hi ∧ 0 < hi ∧ 0 < ratio ∧ ratio^2 * hi < lo ∧
    ∀ a b L, FitsBelow a b L → lo < L := by
  exact ⟨ten_chords, by norm_num [hi], by norm_num [ratio],
    by norm_num [ratio, hi, lo], every_fit⟩

end CalibrationWitness
