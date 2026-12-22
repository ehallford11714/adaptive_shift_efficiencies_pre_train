import SharpBasic
import CalibrationWitness

/-!
# A three-dimensional obstruction to affine stability

This file maps the finite rational certificate to the Euclidean norm and the
common all-chords predicate. Indices count knots from zero.
-/

set_option autoImplicit false
noncomputable section
namespace Sharp

namespace Five
open CalibrationWitness

def toSpace (v : V) : Space 3 := !₂[v.x, v.y, v.z]

def fromSpace (v : Space 3) : V := ⟨v 0, v 1, v 2⟩

lemma norm_sq (v : Space 3) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

lemma err_eq (p q : Space 3) (x : ℝ) (a : V) :
    ‖toSpace a - (p + x • q)‖ ^ 2 = err (fromSpace p) (fromSpace q) x a := by
  rw [norm_sq]
  rfl

lemma chord_eq (x y z : ℝ) (a b c : V) :
    ‖toSpace b - ((1 - (y-x)/(z-x)) • toSpace a + ((y-x)/(z-x)) • toSpace c)‖ ^ 2 =
    chord x y z a b c := by
  rw [norm_sq]
  let v := (y-x)/(z-x)
  change (b.x - ((1-v)*a.x + v*c.x))^2 +
         (b.y - ((1-v)*a.y + v*c.y))^2 +
         (b.z - ((1-v)*a.z + v*c.z))^2 =
         (b.x - (a.x + v*(c.x-a.x)))^2 +
         (b.y - (a.y + v*(c.y-a.y)))^2 +
         (b.z - (a.z + v*(c.z-a.z)))^2
  ring

def time : Fin 5 → ℝ := ![0, u, 1/2, 1-u, 1]
def value : Fin 5 → V := ![v0,v1,v2,v3,v4]
def knots : Finset ℝ := Finset.univ.image time
def data : ℝ → Space 3 := Function.extend time (toSpace ∘ value) (fun _ => 0)

lemma increasing : StrictMono time := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  · exact ordered.1
  · exact ordered.2.1
  · exact ordered.2.2.1
  · exact ordered.2.2.2

lemma at_knot (i : Fin 5) : data (time i) = toSpace (value i) :=
  increasing.injective.extend_apply _ _ i

lemma time_mem (i : Fin 5) : time i ∈ knots :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

lemma count : knots.card ≤ 2*3+1 :=
  Finset.card_image_le.trans (by simp)

set_option maxHeartbeats 1000000 in
lemma ten (i j k : Fin 5) (h₁ : i < j) (h₂ : j < k) :
    chord (time i) (time j) (time k) (value i) (value j) (value k) ≤ hi := by
  obtain ⟨h012,h013,h014,h023,h024,h034,h123,h124,h134,h234⟩ := ten_chords
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals fin_cases k <;> first | contradiction | assumption

lemma defect : Defect (knots : Set ℝ) data (Real.sqrt hi) := by
  intro x hx y hy z hz hxy hyz
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
  rw [at_knot, at_knot, at_knot, Real.le_sqrt (norm_nonneg _) finite_certificate.2.1.le, chord_eq]
  exact ten i j k (increasing.lt_iff_lt.mp hxy) (increasing.lt_iff_lt.mp hyz)

lemma fit_bound {r : ℝ} (h : Fit (knots : Set ℝ) data r) : lo < r^2 := by
  obtain ⟨a,b,hfit⟩ := h
  have kn (i : Fin 5) :
      err (fromSpace a) (fromSpace b) (time i) (value i) ≤ r^2 := by
    rw [← err_eq, ← at_knot]
    exact pow_le_pow_left₀ (norm_nonneg _) (hfit _ (time_mem i)) _
  exact every_fit _ _ _ ⟨kn 0, kn 1, kn 2, kn 3, kn 4⟩

end Five

open CalibrationWitness in
theorem space_lower {C : ℝ} (hC : 0 ≤ C) (h : FiniteGood 3 C) : (0.6370377 : ℝ) ≤ C := by
  have lb := Five.fit_bound
    (h Five.knots Five.data _ (Real.sqrt_nonneg _) Five.count Five.defect)
  rw [mul_pow, Real.sq_sqrt finite_certificate.2.1.le] at lb
  change ratio ≤ C
  by_contra! lt
  have ub := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC lt.le 2)
    finite_certificate.2.1.le
  exact (not_lt_of_ge lb.le) (lt_of_le_of_lt ub finite_certificate.2.2.2.1)

end Sharp
