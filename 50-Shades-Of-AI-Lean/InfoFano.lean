import InfoClassify
import InfoJoint

/-!
# Fano's inequality and a two-sided entropy bound for the best classifier

For every deterministic decoder g, use the auxiliary log-loss forecast
allocating probability 1-e to g's answer and spreading e equally over the
remaining labels, where e is the total probability of an error. This forecast
remains admissible at e = 0 and e = 1. Its excess log loss over the true
conditional law gives the Fano bound and characterizes equality.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.Classify
open scoped Classical
open Finset Entropy LogLoss

variable {X A B : Type*} [Fintype X]

def correct (w : X → ℝ) (p : X → A) (q : X → B) (g : A → B) : ℝ :=
  ∑ x, if q x = g (p x) then w x else 0

variable {w : X → ℝ}

theorem correct_eq (h1 : ∑ x, w x = 1) (p : X → A) (q : X → B) (g : A → B) :
    correct w p q g = 1 - error w p q g := by
  rw [eq_sub_iff_add_eq, ← h1]
  unfold correct error
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split <;> simp

theorem error_nonneg (hw : ∀ x, 0 ≤ w x) (p : X → A) (q : X → B) (g : A → B) :
    0 ≤ error w p q g :=
  sum_nonneg fun x _ => by split <;> first | exact le_rfl | exact hw x

theorem correct_nonneg (hw : ∀ x, 0 ≤ w x) (p : X → A) (q : X → B) (g : A → B) :
    0 ≤ correct w p q g :=
  sum_nonneg fun x _ => by split <;> first | exact le_rfl | exact hw x

/-- Binary entropy in nats, with vanishing boundary products. -/
def binary (e : ℝ) : ℝ := -(1-e) * Real.log (1-e) - e * Real.log e

variable [Fintype B]

def alternatives (B : Type*) [Fintype B] : ℝ := ((Fintype.card B - 1 : ℕ) : ℝ)

theorem alternatives_pos [Nontrivial B] : 0 < alternatives B := by
  unfold alternatives
  exact_mod_cast Nat.sub_pos_of_lt (Fintype.one_lt_card (α := B))

def fanoPredictor (g : A → B) (e : ℝ) (a : A) (b : B) : ℝ :=
  if b = g a then 1-e else e / alternatives B

theorem fano_row [Nontrivial B] (g : A → B) (e : ℝ) (a : A) :
    ∑ b, fanoPredictor g e a b = 1 := by
  have h := alternatives_pos (B := B)
  rw [← add_sum_erase univ (fanoPredictor g e a) (mem_univ (g a))]
  have hs : (∑ b ∈ univ.erase (g a), fanoPredictor g e a b) = e := by
    calc
      _ = ∑ _b ∈ univ.erase (g a), e / alternatives B := by
        refine sum_congr rfl fun b hb => if_neg (mem_erase.mp hb).1
      _ = e := by
        rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul]
        exact mul_div_cancel₀ e h.ne'
  simp [fanoPredictor] at hs ⊢
  linarith

theorem fano_valid [Nontrivial B] (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1)
    (p : X → A) (q : X → B) (g : A → B) :
    Valid (joint w p q) (fanoPredictor g (error w p q g)) where
  nonneg a b := by
    unfold fanoPredictor
    split
    · rw [← correct_eq h1]
      exact correct_nonneg hw p q g
    exact div_nonneg (error_nonneg hw p q g) alternatives_pos.le
  rows a _ := fano_row _ _ _
  support a b hb := by
    obtain ⟨x,hx,hx'⟩ := occupied hb
    change (p x,q x) = (a,b) at hx'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hx'
    unfold fanoPredictor
    split
    next he =>
      rw [← correct_eq h1]
      refine sum_pos' (fun z _ => by split <;> first | exact le_rfl | exact hw z) ?_
      exact ⟨x,mem_univ x,by simpa [he] using hx⟩
    next he =>
      apply div_pos _ alternatives_pos
      refine sum_pos' (fun z _ => by split <;> first | exact le_rfl | exact hw z) ?_
      exact ⟨x,mem_univ x,by simpa [he] using hx⟩

variable [Fintype A]

theorem fano_loss [Nontrivial B] (h1 : ∑ x, w x = 1)
    (p : X → A) (q : X → B) (g : A → B) :
    loss (joint w p q) (fanoPredictor g (error w p q g)) =
      binary (error w p q g) + error w p q g * Real.log (alternatives B) := by
  rw [loss_joint]
  let e := error w p q g
  calc
    _ = -correct w p q g * Real.log (1-e) + -e * Real.log (e / alternatives B) := by
      unfold e correct error
      rw [← sum_neg_distrib, ← sum_neg_distrib, sum_mul, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      by_cases h : q x = g (p x) <;> simp [fanoPredictor, h]
    _ = _ := by
      rw [correct_eq h1]
      change -(1-e) * Real.log (1-e) + -e * Real.log (e / alternatives B) =
        binary e + e * Real.log (alternatives B)
      by_cases h : e = 0
      · simp [h, binary]
      rw [Real.log_div h alternatives_pos.ne']
      unfold binary
      ring

theorem fano [Nontrivial B] (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1)
    (p : X → A) (q : X → B) (g : A → B) :
    cond w q p ≤ binary (error w p q g) + error w p q g * Real.log (alternatives B) := by
  rw [← conditional_joint, ← fano_loss h1]
  exact bayes_bound (joint_nonneg hw p q) (fano_valid hw h1 p q g)

theorem fano_eq_iff [Nontrivial B] (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1)
    (p : X → A) (q : X → B) (g : A → B) :
    cond w q p = binary (error w p q g) + error w p q g * Real.log (alternatives B) ↔
    ∀ a, 0 < mass w p a → ∀ b,
      fanoPredictor g (error w p q g) a b = posterior (joint w p q) a b := by
  rw [← conditional_joint, ← fano_loss h1, eq_comm,
    bayes_eq_iff (joint_nonneg hw p q) (fano_valid hw h1 p q g)]
  simp only [marginal_joint]

theorem bayes_bounds [Nontrivial B] (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1)
    (p : X → A) (q : X → B) :
    ∃ g : A → B, (∀ f, error w p q g ≤ error w p q f) ∧
      2 * Real.log 2 * error w p q g ≤ cond w q p ∧
      cond w q p ≤ binary (error w p q g) + error w p q g * Real.log (alternatives B) := by
  obtain ⟨g,hg,hl⟩ := exists_bayes hw p q
  exact ⟨g,hg,hl,fano hw h1 p q g⟩

end ShadeInfo.Classify
