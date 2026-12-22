import SharpContact
import SharpNormalize
import SharpGrid
import SharpRound
import SharpFinite

/-!
# Quantitative comparison of finite tables with all continuous curves
-/
noncomputable section
namespace Sharp
open Set
variable {d L : ℕ} {h R : ℝ}

theorem const_nonneg (d : ℕ) : 0 ≤ const d :=
  le_csInf (show {C : ℝ | 0 ≤ C ∧ Good d C}.Nonempty from ⟨1,zero_le_one,good_one d⟩)
    (fun _ hc => hc.1)

theorem const_le {C : ℝ} (hc : 0 ≤ C) (hG : Good d C) : const d ≤ C :=
  csInf_le ⟨0,fun _ hm => hm.1⟩ ⟨hc,hG⟩

theorem const_le_one (d : ℕ) : const d ≤ 1 := const_le zero_le_one (good_one d)

theorem good_const (d : ℕ) : Good d (const d) :=
  good_const_of_nonempty ⟨1, zero_le_one, good_one d⟩

theorem good_iff_finite {C : ℝ} (hc : 0 ≤ C) : Good d C ↔ FiniteGood d C :=
  ⟨finite_of_good hc, good_of_finite hc⟩

/-- The two errors allowed for rounding the intercept and slope cost 2h. -/
theorem grid_of_const (hL : 0 < L) (hd : (d : ℝ) / L ≤ h)
    (hp : 0 < h) (hh : h ≤ 1/16) : Grid d L h (const d + 12*h) := by
  have hr : const d * (1+10*h) ≤ const d + 10*h := by
    nlinarith only [mul_le_mul_of_nonneg_right (const_le_one d) hp.le]
  apply Grid.mono (R := const d * (1+10*h) + 2*h) _ (by linarith)
  intro m _ s hs _ v ha
  obtain ⟨hl,hu,hb,hD⟩ := ha
  have fit := good_fit (const_nonneg d) (good_const d) s _ (1+10*h) (by positivity) hD
  exact net_line hL hd hh (by linarith [const_le_one d]) (nodes_sub hL hs) hl hu hb fit

private theorem approximate_knots (hL : 0 < L) (hd : (d : ℝ) / L ≤ h)
    (hp : 0 < h) (hh : h ≤ 1/16)
    (hmesh : ((2*d+3 : ℕ) : ℝ) / L ≤ h^2) (hg : Grid d L h R)
    (f : ℝ → Space d) (hb : ∀ x ∈ Icc (0 : ℝ) 1, ‖f x‖ ≤ 1)
    (hD : Defect (Icc (0 : ℝ) 1) f 1)
    (s : Finset ℝ) (hs : (s : Set ℝ) ⊆ Icc (0 : ℝ) 1)
    (h0 : 0 ∈ s) (h1 : 1 ∈ s) (hm : s.card ≤ 2*d+3) :
    Fit (s : Set ℝ) f (R+3*h) := by
  classical
  obtain ⟨φ,hφ,hclose,hpos⟩ := mesh hs hL
  have hc : ∀ t ∈ s, |φ t - t| ≤ h^2 := by
    intro t ht
    exact (hclose t ht).trans ((div_le_div_of_nonneg_right
      (by exact_mod_cast hm : (s.card : ℝ) ≤ ((2*d+3 : ℕ) : ℝ)) (by positivity)).trans hmesh)
  have hw : ∀ t : ℝ, ∃ y ∈ net d L 2, t ∈ s → ‖f t - y‖ ≤ h := by
    intro t
    by_cases ht : t ∈ s
    · obtain ⟨y,hy,he⟩ := net_approx (R:=2) hL (x:=f t)
        (by push_cast; linarith [hb t (hs ht)])
      exact ⟨y,hy,fun _ => he.trans hd⟩
    · obtain ⟨y,hy,_⟩ := net_approx (d:=d) (R:=2) hL (x:=0) (by simp)
      exact ⟨y,hy,fun hts => (ht hts).elim⟩
  let w : ℝ → Space d := fun t => (hw t).choose
  let g : ℝ → Space d := fun t => w (Function.invFunOn φ (s : Set ℝ) t)
  have hwg : ∀ t ∈ s, ‖f t - g (φ t)‖ ≤ h := by
    intro t ht
    unfold g
    rw [hφ.injOn.leftInvOn_invFunOn ht]
    exact (hw t).choose_spec.2 ht
  let S := s.image φ
  have hsub : S ⊆ nodes L s.card := by
    intro u hu
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨i,hi,he⟩ := hpos t ht
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi),he.symm⟩
  have hg' : admissible S g h := by
    have hsqr : h^2 ≤ 1/4 := by nlinarith
    refine ⟨⟨φ 0,Finset.mem_image_of_mem φ h0,?_⟩,
            ⟨φ 1,Finset.mem_image_of_mem φ h1,?_⟩,?_,?_⟩
    · linarith [(abs_le.mp (hc 0 h0)).2]
    · linarith [(abs_le.mp (hc 1 h1)).1]
    · intro u hu
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hu
      have hle : ‖g (φ t)‖ ≤ ‖f t‖ + ‖f t - g (φ t)‖ := by
        simpa only [sub_sub_cancel] using norm_sub_le (f t) (f t - g (φ t))
      linarith [hb t (hs ht),hwg t ht]
    · unfold S
      rw [Finset.coe_image]
      exact defect_round hp hh hs hD hb hφ hc hwg
  obtain ⟨a,_,b,_,hl,he⟩ := hg.use hm hsub Finset.card_image_le g
    (fun x _ => (hw (Function.invFunOn φ (s : Set ℝ) x)).choose_spec.1) hg'
  refine ⟨a,b,fun t ht => ?_⟩
  have ht' := he _ (Finset.mem_image_of_mem φ ht)
  have hz : ‖(φ t - t) • b‖ ≤ h^2 * 17 := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hc t ht) hl (norm_nonneg _) (sq_nonneg _)
  calc
    _ = ‖((f t - g (φ t)) + (g (φ t) - (a + φ t • b))) + (φ t - t) • b‖ := by
      rw [sub_smul]
      congr 1
      abel
    _ ≤ (h + R) + h^2 * 17 := norm_add_le_of_le (norm_add_le_of_le (hwg t ht) ht') hz
    _ ≤ R + 3*h := by nlinarith

theorem good_of_grid (hL : 0 < L) (hd : (d : ℝ) / L ≤ h)
    (hp : 0 < h) (hh : h ≤ 1/16)
    (hmesh : ((2*d+3 : ℕ) : ℝ) / L ≤ h^2) (hg : Grid d L h R) :
    Good d (R+3*h) := by
  classical
  apply good_of_unit
  intro f hb hD
  let I := Icc (0 : ℝ) 1
  let x : I → ℝ := Subtype.val
  let i₀ : I := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  let i₁ : I := ⟨1, right_mem_Icc.mpr zero_le_one⟩
  have hall : ∃ a b : Space d, ∀ i : I, ‖f (x i) - (a + x i • b)‖ ≤ R + 3*h := by
    apply (affine_fit_iff_small x (f ∘ x) _ i₀ i₁ rfl rfl).mpr
    intro J hJ
    let s := insert 0 (insert 1 (J.image x))
    have hsub : (s : Set ℝ) ⊆ I := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact left_mem_Icc.mpr zero_le_one
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact right_mem_Icc.mpr zero_le_one
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
      exact i.property
    have hc : s.card ≤ 2*d+3 := by
      have he : Module.finrank ℝ (Space d) = d := by simp [Space]
      rw [he] at hJ
      have hc1 : (J.image x).card ≤ J.card := Finset.card_image_le
      have hc2 := Finset.card_insert_le (1:ℝ) (J.image x)
      have hc3 := Finset.card_insert_le (0:ℝ) (insert 1 (J.image x))
      unfold s
      omega
    obtain ⟨a,b,he⟩ := approximate_knots hL hd hp hh hmesh hg f hb hD s hsub
      (by simp [s]) (by simp [s]) hc
    exact ⟨a,b,fun i hi => he (x i) (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem x hi)))⟩
  obtain ⟨a,b,he⟩ := hall
  exact ⟨a,b,fun t ht => he ⟨t,ht⟩⟩
end Sharp
