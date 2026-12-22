import InfoJoint

/-!
# Restricted log information and the exact cost of a change of reading

The no-input reading has type Unit. Its restricted penalty is included
explicitly. Logarithms use base e. Losses and penalties are real-valued
infima over supported decoders, so feasibility is always required.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.Comparison
open LogLoss Entropy

variable {X A B Y : Type*} [Fintype X] [Fintype A] [Fintype B] [Fintype Y]
   {w : X → ℝ} {p : X → A} {r : X → B} {q : X → Y}
   {F : Set (A → Y → ℝ)} {G : Set (B → Y → ℝ)} {U : Set (Unit → Y → ℝ)}

def mutualInfo (w : X → ℝ) (p : X → A) (q : X → Y) : ℝ := H w q - cond w q p

def usable (w : X → ℝ) (p : X → A) (q : X → Y)
    (U : Set (Unit → Y → ℝ)) (F : Set (A → Y → ℝ)) : ℝ :=
  risk (joint w (fun _ => ()) q) U - risk (joint w p q) F

theorem mutual_bounds (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1)
    (p : X → A) (q : X → Y) :
    0 ≤ mutualInfo w p q ∧ mutualInfo w p q ≤ min (H w p) (H w q) := by
  unfold mutualInfo
  refine ⟨sub_nonneg.mpr (cond_le_H hw h1 p q), le_min ?_ ?_⟩
  · linarith [conditional_balance hw p q, cond_nonneg hw p q]
  · exact sub_le_self _ (cond_nonneg hw q p)

theorem gain_bounds (hw : ∀ x, 0 ≤ w x) (h : RefinesOnSupport w p r) (q : X → Y) :
    0 ≤ mutualInfo w p q - mutualInfo w r q ∧ mutualInfo w p q - mutualInfo w r q ≤ H w p - H w r := by
  unfold mutualInfo
  rw [sub_sub_sub_cancel_left]
  exact ⟨sub_nonneg.mpr (cond_mono hw h q), conditional_gap_le hw h q⟩

theorem log_comparison (hw : ∀ x, 0 ≤ w x)
    (hf : Feasible (joint w p q) F) (hg : Feasible (joint w r q) G) :
    risk (joint w p q) F - risk (joint w r q) G =
      penalty (joint w p q) F - penalty (joint w r q) G -
        (mutualInfo w p q - mutualInfo w r q) := by
  rw [joint_decomposition hw hf, joint_decomposition hw hg]
  unfold mutualInfo
  ring

theorem log_comparison_iff (hw : ∀ x, 0 ≤ w x)
    (hf : Feasible (joint w p q) F) (hg : Feasible (joint w r q) G) :
    risk (joint w p q) F ≤ risk (joint w r q) G ↔
      penalty (joint w p q) F - penalty (joint w r q) G ≤
       mutualInfo w p q - mutualInfo w r q := by
  rw [← sub_nonpos, log_comparison hw hf hg, sub_nonpos]

theorem usable_identity (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1)
    (hu : Feasible (joint w (fun _ => ()) q) U) (hf : Feasible (joint w p q) F) :
    usable w p q U F = mutualInfo w p q +
        penalty (joint w (fun _ => ()) q) U - penalty (joint w p q) F := by
  unfold usable mutualInfo
  rw [joint_decomposition hw hu, joint_decomposition hw hf, cond_blind h1 q]
  ring

theorem usable_nonneg (hw : ∀ x, 0 ≤ w x)
    (hu : Feasible (joint w (fun _ => ()) q) U)
    (ignore : ∀ g ∈ U, (fun _ : A => g ()) ∈ F) :
    0 ≤ usable w p q U F := by
  apply sub_nonneg.mpr
  apply risk_lift hw hu
  intro R hR hv
  exact ⟨_,ignore R hR,fun _ y => hv.1 () y,fun _ _ => rfl⟩

theorem marginal_known (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1)
    (hU : posterior (joint w (fun _ => ()) q) ∈ U)
    (hf : Feasible (joint w p q) F) :
    usable w p q U F = mutualInfo w p q - penalty (joint w p q) F := by
  have h := joint_nonneg hw (fun _ => ()) q
  have hu : Feasible (joint w (fun _ => ()) q) U :=
    ⟨_, hU,valid_posterior h⟩
  have e : penalty (joint w (fun _ => ()) q) U = 0 := by
    apply le_antisymm _ (penalty_nonneg h U)
    exact (penalty_le h (valid_posterior h) hU).trans_eq
      ((gibbs_eq_iff h (valid_posterior h)).mpr (by intro a _ y; rfl))
  rw [usable_identity hw h1 hu hf, e, add_zero]

end ShadeInfo.Comparison
