import InfoEntropy
import InfoLogLoss

/-!
# A source, a reading, and a prediction task

Push finite source weights forward to a joint table. Connect the table
log score with conditional entropy, including the loss of information
under deterministic coarsening and the criterion for no such loss.
-/

set_option autoImplicit false
noncomputable section

namespace ShadeInfo.LogLoss
open Finset Entropy
open scoped Classical
variable {A B X Y : Type*} [Fintype X] [Fintype A] [Fintype B] [Fintype Y]

def joint (w : X → ℝ) (p : X → A) (q : X → Y) (a : A) (y : Y) : ℝ :=
  mass w (fun x => (p x,q x)) (a,y)

variable {w : X → ℝ} {p : X → A} {r : X → B} {q : X → Y}

omit [Fintype A] [Fintype Y] in
theorem joint_nonneg (hw : ∀ x, 0 ≤ w x) (p : X → A) (q : X → Y) :
    ∀ a y, 0 ≤ joint w p q a y :=
  fun a y => mass_nonneg hw _ (a,y)

omit [Fintype A] in
theorem marginal_joint (w : X → ℝ) (p : X → A) (q : X → Y) (a : A) :
    marginal (joint w p q) a = mass w p a := by
  unfold marginal joint mass
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single_of_mem (q x) (mem_univ _)]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]

theorem conditional_joint (w : X → ℝ) (p : X → A) (q : X → Y) :
    conditional (joint w p q) = cond w q p := by
  simp only [conditional, loss, posterior, marginal_joint, joint, cond_grouped]

theorem loss_joint (w : X → ℝ) (p : X → A) (q : X → Y) (R : A → Y → ℝ) :
    loss (joint w p q) R = ∑ x, -(w x) * Real.log (R (p x) (q x)) := by
  have h := sum_grouped w (fun x => (p x,q x)) (fun t => Real.log (R t.1 t.2))
  rw [Fintype.sum_prod_type] at h
  exact h.symm

variable {F : Set (A → Y → ℝ)} {G : Set (B → Y → ℝ)}

theorem joint_decomposition (hw : ∀ x, 0 ≤ w x) (hf : Feasible (joint w p q) F) :
    risk (joint w p q) F = cond w q p + penalty (joint w p q) F := by
  rw [restricted_decomposition (joint_nonneg hw p q) hf, conditional_joint]

theorem joint_unrestricted (hw : ∀ x, 0 ≤ w x) (p : X → A) (q : X → Y) :
    risk (joint w p q) Set.univ = cond w q p := by
  rw [unrestricted_risk (joint_nonneg hw p q), conditional_joint]

theorem risk_floor (hw : ∀ x, 0 ≤ w x) (hf : Feasible (joint w p q) F) :
    cond w q p ≤ risk (joint w p q) F := by
  rw [joint_decomposition hw hf]
  exact le_add_of_nonneg_right (penalty_nonneg (joint_nonneg hw p q) F)

omit [Fintype A] in
theorem occupied {a : A} (h : 0 < mass w p a) :
    ∃ x, 0 < w x ∧ p x = a := by
  by_contra! hbad
  apply (not_le_of_gt h)
  apply sum_nonpos
  intro x _
  split
  · exact le_of_not_gt fun hpos => hbad x hpos (by assumption)
  · exact le_rfl

omit [Fintype A] [Fintype B] in
theorem valid_lift (hw : ∀ x, 0 ≤ w x)
    {R : B → Y → ℝ} {T : A → Y → ℝ} (hr : Valid (joint w r q) R)
    (ht : ∀ a y, 0 ≤ T a y) (h : ∀ x, 0 < w x → T (p x) = R (r x)) :
    Valid (joint w p q) T where
  nonneg := ht
  rows a ha := by
    rw [marginal_joint] at ha
    obtain ⟨x,hx,rfl⟩ := occupied ha
    rw [h x hx]
    exact hr.rows (r x) (by rw [marginal_joint]; exact mass_pos hw r hx)
  support a y hy := by
    unfold joint at hy
    obtain ⟨x,hx,he⟩ := occupied hy
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rw [h x hx]
    exact hr.support _ _ (mass_pos hw (fun z => (r z,q z)) hx)

theorem loss_lift {R : B → Y → ℝ} {T : A → Y → ℝ}
    (hw : ∀ x, 0 ≤ w x) (h : ∀ x, 0 < w x → T (p x) = R (r x)) (q : X → Y) :
    loss (joint w p q) T = loss (joint w r q) R := by
  rw [loss_joint, loss_joint]
  refine sum_congr rfl fun x _ => ?_
  rcases (hw x).eq_or_lt with hn|hp
  · simp [← hn]
  · rw [h x hp]

/-- The larger class must be able to simulate the other class on source support.
Pure refinement without the simulation hypothesis need not lower restricted risk. -/
theorem risk_lift (hw : ∀ x, 0 ≤ w x) (hg : Feasible (joint w r q) G)
    (lift : ∀ R ∈ G, Valid (joint w r q) R →
      ∃ T ∈ F, (∀ a y, 0 ≤ T a y) ∧ (∀ x, 0 < w x → T (p x) = R (r x))) :
    risk (joint w p q) F ≤ risk (joint w r q) G := by
  refine le_risk hg fun R hR hr => ?_
  obtain ⟨T,hT,ht,h⟩ := lift R hR hr
  exact (risk_le (joint_nonneg hw p q) (valid_lift hw hr ht h) hT).trans_eq (loss_lift hw h q)

/-- Pull a decoder back along refinement on the positive-mass part of the source.
No representative in the target alphabet is required for an empty row. -/
def pull (w : X → ℝ) (p : X → A) (r : X → B) (R : B → Y → ℝ) (a : A) : Y → ℝ :=
  if h : ∃ x, 0 < w x ∧ p x = a then R (r h.choose) else fun _ => 0

omit [Fintype A] [Fintype B] [Fintype Y] in
theorem pull_apply (href : RefinesOnSupport w p r) (R : B → Y → ℝ)
    (x : X) (hx : 0 < w x) : pull w p r R (p x) = R (r x) := by
  have he : ∃ t, 0 < w t ∧ p t = p x := ⟨x,hx,rfl⟩
  rw [pull, dif_pos he, href _ _ he.choose_spec.1 hx he.choose_spec.2]

omit [Fintype A] [Fintype B] [Fintype Y] in
theorem pull_nonneg (w : X → ℝ) (p : X → A) (r : X → B) {R : B → Y → ℝ}
    (hR : ∀ b y, 0 ≤ R b y) : ∀ a y, 0 ≤ pull w p r R a y := by
  intro a y
  unfold pull
  split
  · exact hR _ _
  · exact le_rfl

omit [Fintype A] [Fintype B] in
theorem valid_pull (hw : ∀ x, 0 ≤ w x) (href : RefinesOnSupport w p r)
    {R : B → Y → ℝ} (hr : Valid (joint w r q) R) :
    Valid (joint w p q) (pull w p r R) :=
  valid_lift hw hr (pull_nonneg w p r hr.nonneg) (pull_apply href R)

theorem conditional_gap (hw : ∀ x, 0 ≤ w x) (href : RefinesOnSupport w p r) (q : X → Y) :
    cond w q r - cond w q p =
      weightedKL (joint w p q) (pull w p r (posterior (joint w r q))) := by
  have hvalid := valid_pull hw href (valid_posterior (joint_nonneg hw r q))
  have he := decomposition (joint_nonneg hw p q) hvalid
  rw [loss_lift hw (pull_apply href _) q, ← conditional, conditional_joint, conditional_joint] at he
  exact sub_eq_of_eq_add' he

theorem cond_mono (hw : ∀ x, 0 ≤ w x) (href : RefinesOnSupport w p r) (q : X → Y) :
    cond w q p ≤ cond w q r := by
  rw [← sub_nonneg, conditional_gap hw href q]
  exact gibbs (joint_nonneg hw p q) (valid_pull hw href (valid_posterior (joint_nonneg hw r q)))

theorem cond_eq_iff (hw : ∀ x, 0 ≤ w x) (href : RefinesOnSupport w p r) (q : X → Y) :
    cond w q p = cond w q r ↔
      ∀ x, 0 < w x → posterior (joint w p q) (p x) = posterior (joint w r q) (r x) := by
  have hvalid := valid_pull hw href (valid_posterior (joint_nonneg hw r q))
  rw [eq_comm, ← sub_eq_zero, conditional_gap hw href, gibbs_eq_iff (joint_nonneg hw p q) hvalid]
  constructor
  · intro h x hx
    have he := funext (h (p x) (by rw [marginal_joint]; exact mass_pos hw p hx))
    rw [pull_apply href _ x hx] at he
    exact he.symm
  · intro h a ha y
    rw [marginal_joint] at ha
    obtain ⟨x,hx,rfl⟩ := occupied ha
    rw [pull_apply href _ x hx, h x hx]

omit [Fintype Y] in
theorem cond_blind (h1 : ∑ x, w x = 1) (q : X → Y) :
    cond w q (fun _ => ()) = H w q := by
  simp [Entropy.cond, H, mass, h1]

theorem cond_le_H (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1) (p : X → A) (q : X → Y) :
    cond w q p ≤ H w q := by
  rw [← cond_blind h1 q]
  exact cond_mono hw (fun _ _ _ _ _ => rfl) q

omit [Fintype A] [Fintype B] [Fintype Y] in
/-- The extra task information retained by a finer reading is at most the
entropy added by refining the reading. -/
theorem conditional_gap_le (hw : ∀ x, 0 ≤ w x) (href : RefinesOnSupport w p r) (q : X → Y) :
    cond w q r - cond w q p ≤ H w p - H w r := by
  have href' : RefinesOnSupport w (fun x => (p x,q x)) (fun x => (r x,q x)) := by
    intro x y hx hy he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    exact Prod.ext (href x y hx hy h₁) h₂
  have h := H_mono_support hw href'
  rw [chain_rule hw, chain_rule hw] at h
  linarith

end ShadeInfo.LogLoss
