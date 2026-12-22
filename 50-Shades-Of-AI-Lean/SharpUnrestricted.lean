import SharpApprox

/-!
## Affine stability without continuity
The all-weights affine stability question on the unit interval has the
same answer for arbitrary, bounded, and continuous observations.
-/
namespace Sharp
open Set Module
local notation "I" => Icc (0 : ℝ) 1

def AllGood (d : ℕ) (C : ℝ) : Prop :=
  ∀ f : ℝ → Space d, ∀ δ : ℝ, 0 ≤ δ → Defect I f δ → Fit I f (C*δ)

def BoundedGood (d : ℕ) (C : ℝ) : Prop :=
  ∀ f : ℝ → Space d, (∃ M : ℝ, ∀ t ∈ I, ‖f t‖ ≤ M) →
    ∀ δ : ℝ, 0 ≤ δ → Defect I f δ → Fit I f (C*δ)

theorem allGood_iff {d : ℕ} {C : ℝ} (hc : 0 ≤ C) : AllGood d C ↔ Good d C := by
  refine ⟨fun H f δ hp _ => H f δ hp, ?_⟩
  intro H f δ hp hD
  let x : ↥I → ℝ := Subtype.val
  let y : ↥I → Space d := f ∘ x
  let p : ↥I := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  let q : ↥I := ⟨1, right_mem_Icc.mpr zero_le_one⟩
  have ha : ∀ J : Finset ↥I, J.card ≤ 2 * finrank ℝ (Space d) + 1 →
      ∃ a b : Space d, ∀ i ∈ J, ‖y i - (a + x i • b)‖ ≤ C*δ := by
    intro J _
    have sub : (↑(J.image x) : Set ℝ) ⊆ I := by
      intro t ht
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
      exact i.property
    obtain ⟨a,b,hab⟩ := good_fit hc H (J.image x) f δ hp
      (fun i hi j hj k hk => hD i (sub hi) j (sub hj) k (sub hk))
    exact ⟨a,b,fun i hi => hab (x i) (Finset.mem_image_of_mem x hi)⟩
  obtain ⟨a,b,hab⟩ := (affine_fit_iff_small x y (C*δ) p q rfl rfl).mpr ha
  exact ⟨a,b,fun t ht => hab ⟨t,ht⟩⟩

theorem boundedGood_iff {d : ℕ} {C : ℝ} (hc : 0 ≤ C) :
    BoundedGood d C ↔ Good d C := by
  refine ⟨fun h => good_of_unit ?_, fun h f _ => (allGood_iff hc).mpr h f⟩
  intro f hb hD
  simpa using h f ⟨1,hb⟩ 1 zero_le_one hD

theorem unrestricted_constants (d : ℕ) :
    sInf {C : ℝ | 0 ≤ C ∧ AllGood d C} = const d ∧
    sInf {C : ℝ | 0 ≤ C ∧ BoundedGood d C} = const d := by
  constructor
  · unfold const
    congr 1
    ext C
    exact and_congr_right fun h => allGood_iff h
  · unfold const
    congr 1
    ext C
    exact and_congr_right fun h => boundedGood_iff h

end Sharp
