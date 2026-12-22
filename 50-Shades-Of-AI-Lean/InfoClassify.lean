import InfoEntropy

/-!
# Conditional entropy controls the error of a best classifier

Finite forms of the Hellman–Raviv inequality in nats. Each label is
predicted by a most frequent task value in that fiber. No lower bound
on the individual source weights is needed.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.Classify

open Finset Entropy
open scoped Classical

variable {X A B : Type*}

private theorem small_max {b M : ℝ} (hb : 0 < b) (hs : 2*b ≤ M) :
    2 * Real.log 2 * (M-b) ≤ M * (Real.log M - Real.log b) := by
  have h2 : (0:ℝ) < 2 := by norm_num
  have hm : 0 < M := (mul_pos h2 hb).trans_le hs
  have h := Real.log_le_sub_one_of_pos (div_pos (mul_pos h2 hb) hm)
  rw [Real.log_div (mul_pos h2 hb).ne' hm.ne', Real.log_mul h2.ne' hb.ne'] at h
  have h' := mul_le_mul_of_nonneg_right h hm.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hm.ne'] at h'
  have h'' := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos h2)
    (sub_nonneg.mpr hs)
  linarith

/-- A single row may have arbitrary total mass M, including zero. -/
theorem row_bound [Fintype B] {m : B → ℝ} {M : ℝ} (hw : ∀ i, 0 ≤ m i)
    (hM : ∑ i, m i = M) {b : B} (hb : ∀ i, m i ≤ m b) :
    2 * Real.log 2 * (M - m b) ≤ ∑ i, m i * (Real.log M - Real.log (m i)) := by
  have hm (i : B) : m i ≤ M := (single_le_sum (f := m)
    (fun j _ => hw j) (mem_univ i)).trans_eq hM
  have hres : ∑ i ∈ univ.erase b, m i = M - m b := by
    rw [sum_erase_eq_sub (mem_univ b), hM]
  rcases (hw b).eq_or_lt with hz | hp
  · have h0 (i : B) : m i = 0 := le_antisymm ((hb i).trans_eq hz.symm) (hw i)
    simp [← hM, h0]
  rcases le_total (2*m b) M with hs | hs
  · apply (small_max hp hs).trans
    calc
      M * (Real.log M - Real.log (m b)) =
          ∑ i, m i * (Real.log M - Real.log (m b)) := by rw [← sum_mul, hM]
      _ ≤ _ := by
        refine sum_le_sum fun i _ => ?_
        rcases (hw i).eq_or_lt with hz | hpos
        · rw [← hz, zero_mul, zero_mul]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_left
          (Real.log_le_log hpos (hb i)) _) hpos.le
  · have hl := sub_nonneg.mpr (Real.log_le_log hp (hm b))
    rw [← add_sum_erase univ (fun i => m i * (Real.log M - Real.log (m i))) (mem_univ b)]
    have ht : (M - m b) * (Real.log M - Real.log (m b)) ≤
        m b * (Real.log M - Real.log (m b)) :=
      mul_le_mul_of_nonneg_right (by linarith) hl
    apply le_trans _ (add_le_add_right ht _)
    rw [← hres, mul_sum, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    rcases (hw i).eq_or_lt with hz | hpos
    · simp [← hz]
    have hm' : m b + m i ≤ M := by
      have hle := single_le_sum (f := m) (s := univ.erase b) (fun j _ => hw j) hi
      rw [hres] at hle
      linarith
    have pair := mul_le_mul_of_nonneg_right (split_log hp hpos hm') hpos.le
    linarith

variable [Fintype X]

/-- Total misclassified source mass. -/
def error (w : X → ℝ) (p : X → A) (q : X → B) (g : A → B) : ℝ :=
  ∑ x, if q x = g (p x) then 0 else w x

/-- The mass of a task label on a given fiber. -/
def cell (w : X → ℝ) (p : X → A) (q : X → B) (a : A) (b : B) : ℝ :=
  mass w (fun x => (p x,q x)) (a,b)

theorem error_grouped [Fintype A] (w : X → ℝ) (p : X → A) (q : X → B) (g : A → B) :
    error w p q g = ∑ a, (mass w p a - cell w p q a (g a)) := by
  unfold cell mass error
  simp only [← sum_sub_distrib]
  rw [sum_comm (s := univ (α := A))]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single_of_mem (p x) (mem_univ _)]
  · by_cases ht : q x = g (p x) <;> simp [ht]
  · intro a _ h
    simp [Ne.symm h]

theorem cell_sum [Fintype B] (w : X → ℝ) (p : X → A) (q : X → B) (a : A) :
    ∑ b, cell w p q a b = mass w p a := by
  unfold cell mass
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single_of_mem (q x) (mem_univ _)]
  · simp
  · intro b _ h
    simp [Ne.symm h]

variable [Fintype A] [Fintype B]
variable {w : X → ℝ} {p : X → A} {q : X → B} {g : A → B}

omit [Fintype B] in
/-- Every decoder choosing a maximal cell in each row minimizes 0–1 error. -/
theorem error_optimal (h : ∀ a b, cell w p q a b ≤ cell w p q a (g a)) (f : A → B) :
    error w p q g ≤ error w p q f := by
  rw [error_grouped, error_grouped]
  exact sum_le_sum fun a _ => sub_le_sub_left (h a (f a)) _

/-- The Hellman–Raviv inequality in natural log units. -/
theorem hellman_raviv (hw : ∀ x, 0 ≤ w x)
    (h : ∀ a b, cell w p q a b ≤ cell w p q a (g a)) :
    2 * Real.log 2 * error w p q g ≤ cond w q p := by
  rw [error_grouped, cond_grouped, mul_sum]
  refine sum_le_sum fun a _ => ?_
  have hc (b : B) : 0 ≤ cell w p q a b := mass_nonneg hw _ _
  refine (row_bound hc (cell_sum w p q a) (h a)).trans_eq ?_
  refine sum_congr rfl fun b _ => ?_
  change _ = -(cell w p q a b) * Real.log (cell w p q a b / mass w p a)
  rcases (hc b).eq_or_lt with hz | hp
  · rw [← hz, zero_mul, neg_zero, zero_mul]
  have hm := hp.trans_le ((single_le_sum (f := cell w p q a)
    (fun j _ => hc j) (mem_univ b)).trans_eq (cell_sum w p q a))
  rw [Real.log_div hp.ne' hm.ne']
  ring

/-- A deterministic decoder minimizing classification error exists.
The same decoder satisfies the entropy bound. -/
theorem exists_bayes [Nonempty B] (hw : ∀ x, 0 ≤ w x) (p : X → A) (q : X → B) :
    ∃ g : A → B, (∀ f : A → B, error w p q g ≤ error w p q f) ∧
      2 * Real.log 2 * error w p q g ≤ cond w q p := by
  have hh (a : A) : ∃ b : B, ∀ c, cell w p q a c ≤ cell w p q a b := by
    obtain ⟨b,_,hb⟩ := exists_max_image univ (cell w p q a) univ_nonempty
    exact ⟨b,fun c => hb c (mem_univ c)⟩
  choose g hg using hh
  exact ⟨g,error_optimal hg,hellman_raviv hw hg⟩

theorem sharp_two_atoms (m : ℝ) (hm : 0 < m) (g : Unit → Bool) :
    2 * Real.log 2 * error (fun _ : Bool => m) (fun _ => ()) id g =
    cond (fun _ : Bool => m) id (fun _ => ()) := by
  rw [two_atom_equality m hm]
  cases he : g () <;> simp [error, Fintype.sum_bool, he] <;> ring

end ShadeInfo.Classify
