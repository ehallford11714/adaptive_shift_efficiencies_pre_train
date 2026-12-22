import InfoEntropy

/-!
# A label-blind transition test for two labels

Weights are the joint masses of each label and old site. The two kernels
describe the conditional law of the new site given both old site and label.
The comparison fixes the old joint law and replaces both conditional laws
by one kernel. Normalizing the total input mass to one gives probability TV.
Zero-weight rows may have any stochastic conditional law.

The identities concern the supplied distribution. A positive empirical gap
alone need not establish a population effect or identify its mechanism.
-/
set_option autoImplicit false
noncomputable section
namespace ShadeInfo.FlowTest
open Finset

variable {I J : Type*} [Fintype I] [Fintype J]

def Stochastic (P : I → J → ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ ∀ i, ∑ j, P i j = 1

/-- TV from the observed joint law to the one using K for both labels. -/
def distance (w v : I → ℝ) (P Q K : I → J → ℝ) : ℝ :=
  (∑ i, ∑ j, (w i * |P i j - K i j| + v i * |Q i j - K i j|)) / 2

def gap (w v : I → ℝ) (P Q : I → J → ℝ) : ℝ :=
  (∑ i, ∑ j, min (w i) (v i) * |P i j - Q i j|) / 2

/-- In ties choose the conditional law for the first label. -/
def majority (w v : I → ℝ) (P Q : I → J → ℝ) (i : I) : J → ℝ :=
  if v i ≤ w i then P i else Q i

variable {w v : I → ℝ} {P Q : I → J → ℝ}

theorem entry_lower {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p q z : ℝ) :
    min a b * |p-q| ≤ a * |p-z| + b * |q-z| := by
  have h := abs_sub_le p z q
  rw [abs_sub_comm z q] at h
  refine (mul_le_mul_of_nonneg_left h (le_min ha hb)).trans ?_
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _))

theorem gap_le (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) (P Q K : I → J → ℝ) :
    gap w v P Q ≤ distance w v P Q K := by
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 2)
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => entry_lower (hw i) (hv i) _ _ _

omit [Fintype I] in
theorem majority_stochastic (w v : I → ℝ) (hp : Stochastic P) (hq : Stochastic Q) :
    Stochastic (majority w v P Q) := by
  constructor
  · intro i j
    unfold majority
    split
    · exact hp.1 i j
    · exact hq.1 i j
  · intro i
    by_cases h : v i ≤ w i
    · simpa only [majority,if_pos h] using hp.2 i
    · simpa only [majority,if_neg h] using hq.2 i

theorem majority_distance (w v : I → ℝ) (P Q : I → J → ℝ) :
    distance w v P Q (majority w v P Q) = gap w v P Q := by
  unfold distance gap
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : v i ≤ w i
  · simp [majority,h,min_eq_right h,abs_sub_comm (Q i j) (P i j)]
  · simp [majority,h,min_eq_left (le_of_not_ge h)]

theorem minimum (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (hp : Stochastic P) (hq : Stochastic Q) :
    IsLeast {d | ∃ K, Stochastic K ∧ distance w v P Q K = d} (gap w v P Q) := by
  refine ⟨⟨majority w v P Q,majority_stochastic w v hp hq,majority_distance _ _ _ _⟩,?_⟩
  rintro _ ⟨K,_,rfl⟩
  exact gap_le hw hv P Q K

theorem gap_zero_iff (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) :
    gap w v P Q = 0 ↔ ∀ i, 0 < w i → 0 < v i → P i = Q i := by
  have h (i : I) (j : J) : 0 ≤ min (w i) (v i) * |P i j - Q i j| :=
    mul_nonneg (le_min (hw i) (hv i)) (abs_nonneg _)
  constructor
  · intro hz i hi hj
    unfold gap at hz
    have hx := (div_eq_zero_iff.mp hz).resolve_right (by norm_num)
    have ht := (sum_eq_zero_iff_of_nonneg
      (fun k _ => sum_nonneg fun j _ => h k j)).mp hx i (mem_univ i)
    funext j
    have he := (sum_eq_zero_iff_of_nonneg (fun z _ => h i z)).mp ht j (mem_univ j)
    exact sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
      (ne_of_gt (lt_min hi hj))))
  · intro he
    unfold gap
    suffices ∀ i j, min (w i) (v i) * |P i j - Q i j| = 0 by simp [this]
    intro i j
    rcases (le_min (hw i) (hv i)).eq_or_lt with h|h
    · rw [← h,zero_mul]
    · rw [he i (lt_min_iff.mp h).1 (lt_min_iff.mp h).2,sub_self,abs_zero,mul_zero]

theorem binary_gap {P Q : I → Bool → ℝ} (w v : I → ℝ)
    (hp : Stochastic P) (hq : Stochastic Q) :
    gap w v P Q = ∑ i, min (w i) (v i) * |P i true - Q i true| := by
  unfold gap
  rw [div_eq_iff (by norm_num : (2:ℝ) ≠ 0),sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have ha := hp.2 i
  have hb := hq.2 i
  rw [Fintype.sum_bool] at ha hb ⊢
  rw [show P i false - Q i false = -(P i true - Q i true) by linarith only [ha,hb], abs_neg]
  ring

theorem binary_minimum {P Q : I → Bool → ℝ} (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (hp : Stochastic P) (hq : Stochastic Q) :
    IsLeast {d | ∃ K, Stochastic K ∧ distance w v P Q K = d}
      (∑ i, min (w i) (v i) * |P i true - Q i true|) := by
  rw [← binary_gap w v hp hq]
  exact minimum hw hv hp hq

end ShadeInfo.FlowTest
