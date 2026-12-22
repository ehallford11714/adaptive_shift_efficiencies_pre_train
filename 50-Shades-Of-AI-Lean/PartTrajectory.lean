import PartEnvelope

/-! A shared assignment with a separate symbol geometry at each checkpoint. -/
set_option autoImplicit false
noncomputable section
namespace ShadeInfo.GridEnvelope
open PartBounds
universe u
variable {X A : Type u} [PseudoMetricSpace A] [Fintype X] [Nonempty X]
    {T : Type*} [Fintype T] [Nonempty T] {K Δ η : ℝ} {m k : ℕ}

def jointly (p : T → X → A) (K Δ : ℝ) (m : ℕ) (η : ℝ) (c : X → Fin k) : Prop :=
  ∃ g : T → Fin k → X → ℝ, ∀ t, Accurate (p t) (g t ∘ c) K 1 Δ m η

def worst (p : T → X → A) (K Δ : ℝ) (m : ℕ) (x y : X) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun t => env (p t) K Δ m x y)

theorem shared_iff (p : T → X → A) (hK : 0 ≤ K) (hΔ : 0 < Δ) (hm : 1 ≤ m)
    (c : X → Fin k) :
    jointly p K Δ m η c ↔ Proper (worst p K Δ m) (2*η) c := by
  constructor
  · rintro ⟨g,hg⟩ x y h
    obtain ⟨t,_,ht⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun t => env (p t) K Δ m x y)
    change Finset.univ.sup' Finset.univ_nonempty (fun t => env (p t) K Δ m x y) =
      env (p t) K Δ m x y at ht
    apply (partition_iff (p t) hK hΔ hm c).mp ⟨g t,hg t⟩ x y
    exact lt_of_lt_of_eq h ht
  · intro hc
    have he (t : T) : ∃ g : Fin k → X → ℝ, Accurate (p t) (g ∘ c) K 1 Δ m η := by
      apply (partition_iff (p t) hK hΔ hm c).mpr
      intro x y h
      exact hc x y (lt_of_lt_of_le h
        (Finset.le_sup' (fun s => env (p s) K Δ m x y) (Finset.mem_univ t)))
    exact Classical.axiomOfChoice he

theorem shared_minimum (p : T → X → A) (hK : 0 ≤ K) (hΔ : 0 < Δ) (hm : 1 ≤ m) (η : ℝ) :
    sInf {n : ℕ | ∃ c : X → Fin n, jointly p K Δ m η c} =
      chromatic (worst p K Δ m) (2*η) := by
  unfold chromatic
  congr 1
  ext n
  exact exists_congr (fun c => shared_iff p hK hΔ hm c)

end ShadeInfo.GridEnvelope
