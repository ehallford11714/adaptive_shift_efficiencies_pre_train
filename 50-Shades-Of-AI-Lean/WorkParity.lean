import DynLedger

/-!
# Two ways to obtain the same one-bit gain

Two equiprobable input bits can be revealed in sequence, or retained together
in a memory where the observer must select a single coordinate globally. An
invertible change of coordinates exposes parity. The restricted decoder is
the same before and after rewriting. Logarithms are natural throughout.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.Parity
open Entropy LogLoss Ledger

abbrev State := Bool × Bool

def weight (_ : State) : ℝ := 1 / 4
def target (x : State) : Bool := x.1 ^^ x.2
def blank (_ : State) : Unit := ()
def recode (x : State) : State := (target x, x.2)

theorem nonneg (x : State) : 0 ≤ weight x := by norm_num [weight]
theorem normalized : ∑ x, weight x = 1 := by
  norm_num [weight, Fintype.sum_prod_type, Fintype.sum_bool]

theorem involutive : Function.Involutive recode := by
  rintro ⟨a,b⟩
  cases a <;> cases b <;> rfl

theorem entropy : H weight target = Real.log 2 := by
  have h : Real.log ((1:ℝ)/2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  norm_num [H, weight, target, mass, Fintype.sum_prod_type, Fintype.sum_bool, h]
  ring

theorem initial : cond weight target blank = Real.log 2 :=
  (cond_blind normalized target).trans entropy

theorem given_first : cond weight target Prod.fst = Real.log 2 := by
  have h : Real.log ((1:ℝ)/2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  norm_num [Entropy.cond, weight, target, mass, Fintype.sum_prod_type, Fintype.sum_bool, h]
  ring

theorem given_second : cond weight target Prod.snd = Real.log 2 := by
  have h : Real.log ((1:ℝ)/2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  norm_num [Entropy.cond, weight, target, mass, Fintype.sum_prod_type, Fintype.sum_bool, h]
  ring

theorem given_both : cond weight target id = 0 :=
  (cond_zero_iff nonneg).mpr fun _ _ _ _ h => congrArg target h

theorem given_parity : cond weight target target = 0 :=
  (cond_zero_iff nonneg).mpr fun _ _ _ _ h => h

theorem given_recoding : cond weight target recode = 0 :=
  (cond_zero_iff nonneg).mpr fun _ _ _ _ h => congrArg Prod.fst h

/-- The first revelation gives no target information. The second gives one bit. -/
theorem successive_acquisitions :
    acquired weight target blank Prod.fst = 0 ∧
    acquired weight target Prod.fst Prod.snd = Real.log 2 := by
  have he : cond weight target (fun x => (blank x,x.1)) =
      cond weight target Prod.fst := by
    have h₁ : RefinesOnSupport weight (fun x => (blank x,x.1)) Prod.fst :=
      fun _ _ _ _ h => congrArg Prod.snd h
    have h₂ : RefinesOnSupport weight Prod.fst (fun x => (blank x,x.1)) :=
      fun _ _ _ _ h => Prod.ext rfl h
    exact le_antisymm (cond_mono nonneg h₁ target) (cond_mono nonneg h₂ target)
  unfold acquired
  change cond weight target blank - cond weight target (fun x => (blank x,x.1)) = 0 ∧
    cond weight target Prod.fst - cond weight target id = Real.log 2
  rw [initial, he, given_first, given_both, sub_self, sub_zero]
  exact ⟨rfl, rfl⟩

/-- Any posterior model after choosing the first or the second coordinate.
The choice is made once for all states. -/
def oneCoordinate : Set (State → Bool → ℝ) :=
  {T | (∃ R : Bool → Bool → ℝ, T = R ∘ Prod.fst) ∨
       (∃ R : Bool → Bool → ℝ, T = R ∘ Prod.snd)}

theorem feasible (p : State → State) :
    Feasible (joint weight p target) oneCoordinate := by
  let R := posterior (joint weight (Prod.fst ∘ p) target)
  have hv : Valid (joint weight (Prod.fst ∘ p) target) R :=
    valid_posterior (joint_nonneg nonneg _ _)
  refine ⟨R ∘ Prod.fst, Or.inl ⟨R, rfl⟩, ?_⟩
  exact valid_lift nonneg hv (fun a y => hv.nonneg a.1 y) (fun _ _ => rfl)

private theorem projected_bound (p : State → State) (g : State → Bool)
    (hg : ∀ a, g (a,a) = a) (R : Bool → Bool → ℝ)
    (hv : Valid (joint weight p target) (R ∘ g)) :
    cond weight target (g ∘ p) ≤ loss (joint weight p target) (R ∘ g) := by
  have hn (a y : Bool) : 0 ≤ R a y := by
    have ht := hv.nonneg (a,a) y
    rw [Function.comp_apply, hg] at ht
    exact ht
  have h : Valid (joint weight (g ∘ p) target) R :=
    valid_lift nonneg hv hn (fun _ _ => rfl)
  rw [← conditional_joint, loss_joint]
  have hb := bayes_bound (joint_nonneg nonneg _ _) h
  rw [loss_joint] at hb
  exact hb

private theorem projected_upper (p : State → State) (g : State → Bool)
    (hg : ∀ R : Bool → Bool → ℝ, R ∘ g ∈ oneCoordinate) :
    risk (joint weight p target) oneCoordinate ≤ cond weight target (g ∘ p) := by
  rw [← joint_unrestricted nonneg]
  have h : Feasible (joint weight (g ∘ p) target) Set.univ :=
    ⟨_, Set.mem_univ _, valid_posterior (joint_nonneg nonneg _ _)⟩
  apply risk_lift nonneg h
  intro R _ hv
  exact ⟨_,hg R,fun a y => hv.nonneg (g a) y,fun _ _ => rfl⟩

/-- For any encoding into two bits, selecting one coordinate and then fitting
a probability table has optimum equal to the smaller residual entropy. -/
theorem coordinate_risk (p : State → State) :
    risk (joint weight p target) oneCoordinate =
      min (cond weight target (Prod.fst ∘ p)) (cond weight target (Prod.snd ∘ p)) := by
  apply le_antisymm
  · exact le_min (projected_upper p Prod.fst (fun R => Or.inl ⟨R,rfl⟩))
      (projected_upper p Prod.snd (fun R => Or.inr ⟨R,rfl⟩))
  · apply le_risk (feasible p)
    rintro T (⟨R,rfl⟩ | ⟨R,rfl⟩) hv
    · exact (min_le_left _ _).trans (projected_bound p Prod.fst (fun _ => rfl) R hv)
    · exact (min_le_right _ _).trans (projected_bound p Prod.snd (fun _ => rfl) R hv)

/-- Both representations reveal parity to an unrestricted decoder. With
one fixed projection, only the second representation permits zero loss. -/
theorem same_information :
    Comparison.mutualInfo weight id target = Comparison.mutualInfo weight recode target ∧
    risk (joint weight id target) oneCoordinate = Real.log 2 ∧
    risk (joint weight recode target) oneCoordinate = 0 := by
  rw [Comparison.mutualInfo, Comparison.mutualInfo, given_both, given_recoding,
    coordinate_risk, coordinate_risk]
  change _ ∧ min (cond weight target Prod.fst) (cond weight target Prod.snd) = _ ∧
    min (cond weight target target) (cond weight target Prod.snd) = 0
  rw [given_first, given_second, given_parity, min_self,
    min_eq_left (Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num))]
  exact ⟨rfl,rfl,rfl⟩

/-- The same loss reduction occurs under sequential acquisition and recoding.
The latter involves no fresh evidence. -/
theorem equal_improvement :
    risk (joint weight Prod.fst target) Set.univ - risk (joint weight id target) Set.univ =
      risk (joint weight id target) oneCoordinate -
        risk (joint weight recode target) oneCoordinate ∧
    acquired weight target Prod.fst Prod.snd = Real.log 2 ∧
    acquired weight target id recode = 0 := by
  refine ⟨?_, successive_acquisitions.2, ?_⟩
  · rw [joint_unrestricted nonneg, joint_unrestricted nonneg, given_first,
      given_both, same_information.2.1, same_information.2.2]
  · exact internal_zero nonneg (p := @id State) (z := recode)
      (fun _ _ _ _ h => congrArg recode h) target

end ShadeInfo.Parity
