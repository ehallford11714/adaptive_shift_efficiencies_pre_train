import InfoGrid

/-!
# Finite-state resolution of quantized task profiles

A path estimate counts distinct potential levels, avoiding any need to
choose simple paths in the presence of zero-capacity edges.
-/
set_option autoImplicit false
noncomputable section
namespace ShadeInfo.Lip
open Finset
variable {X A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    {K L Δ ε : ℝ} [Fintype X]

/-- Along each optimal step the potential drops by at most s.
The number of distinct downward levels is bounded by the number of states. -/
theorem potential_bound (c : X → X → ℕ) (h : X → ℝ) (x y : X)
    (hy : h y = 0) {s : ℝ} (hs : 0 ≤ s)
    (step : ∀ i j, shortest c i y = c i j + shortest c j y → h i ≤ h j + s) :
    h x ≤ ((Fintype.card X : ℝ) - 1) * s := by
  classical
  let below (u : ℝ) := univ.filter (fun z => h z < u)
  have aux (i : X) (n : ℕ) (r : RouteCost c i y n) (hn : shortest c i y = n) :
      ∀ u : ℝ, u ≤ h i → u ≤ ((below u).card : ℝ) * s := by
    generalize hz : y = z at r
    induction r with
    | nil k =>
      intro u hu
      have hk : h k = 0 := hz ▸ hy
      exact (hu.trans hk.le).trans (by positivity)
    | @cons i j v m r ih =>
      subst v
      have he : shortest c j y = m := by
        have lo := shortest_le_route r
        have hh := shortest_step c i j y
        omega
      intro u hu
      rcases le_or_gt u (h j) with hj|hj
      · exact ih he rfl u hj
      · have hi := ih he rfl (h j) le_rfl
        have hc : (below (h j)).card < (below u).card := by
          apply card_lt_card
          apply (ssubset_iff_of_subset (show below (h j) ⊆ below u from by
            intro a ha
            exact mem_filter.mpr ⟨mem_univ a, ((mem_filter.mp ha).2).trans hj⟩)).mpr
          exact ⟨j, mem_filter.mpr ⟨mem_univ j,hj⟩,
            fun hfalse => lt_irrefl _ (mem_filter.mp hfalse).2⟩
        have hc' : ((below (h j)).card : ℝ) + 1 ≤ ((below u).card : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hc
        have hdrop := step i j (by omega)
        linarith only [hdrop,hi,hu,mul_le_mul_of_nonneg_right hc' hs]
  have hc : (below (h x)).card < Fintype.card X := by
    rw [← card_univ]
    exact card_lt_card (filter_ssubset.mpr ⟨x,mem_univ _,lt_irrefl _⟩)
  have hc' : ((below (h x)).card : ℝ) ≤ (Fintype.card X : ℝ) - 1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast Nat.succ_le_of_lt hc
  exact (aux x _ (shortest_attained c x y) rfl (h x) le_rfl).trans
    (mul_le_mul_of_nonneg_right hc' hs)

theorem finite_path_estimate (p : X → A) (hK : 0 ≤ K) (hΔ : 0 < Δ)
    (he : 2*ε ≤ Δ) (x y : X) :
    K * dist (p x) (p y) ≤ Δ * shortest (capacity p K Δ ε) x y +
      ((Fintype.card X : ℝ)-1) * (Δ-2*ε) := by
  let c := capacity p K Δ ε
  let h (i : X) := K * dist (p i) (p y) - Δ * shortest c i y
  have hy : h y = 0 := by simp [h,shortest_self]
  have step (i j : X) (heq : shortest c i y = c i j + shortest c j y) :
      h i ≤ h j + (Δ-2*ε) := by
    have htri := mul_le_mul_of_nonneg_left (dist_triangle (p i) (p j) (p y)) hK
    have hcost : K * dist (p i) (p j) + 2*ε < ((c i j : ℝ)+1) * Δ :=
      (div_lt_iff₀ hΔ).mp (Nat.lt_floor_add_one _)
    unfold h
    rw [heq, Nat.cast_add]
    linarith only [htri,hcost]
  have v := potential_bound c h x y hy (sub_nonneg.mpr he) step
  unfold h c at v
  linarith only [v]

/-- Passing to the last threshold below a change of capacity. -/
theorem final_threshold {a b N T : ℝ} (hN : 0 < N) (hT : 0 < T)
    (h : ∀ t : ℝ, 0 ≤ t → t < T → a ≤ b + N * (T-t)) : a ≤ b := by
  apply le_of_forall_pos_lt_add
  intro δ hδ
  let s := min T (δ / (N+1))
  have hs : 0 < s := lt_min hT (by positivity)
  have hsT : s ≤ T := min_le_left _ _
  have hsδ : s * (N+1) ≤ δ :=
    (le_div_iff₀ (by positivity : 0 < N+1)).mp (min_le_right _ _)
  have hi := h (T-s) (sub_nonneg.mpr hsT) (sub_lt_self _ hs)
  linarith only [hi,hsδ,hs]

theorem resolution_one_pair (p : X → A) (r : X → B) (m : ℕ)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hΔ : 0 < Δ) (hn : 2 ≤ Fintype.card X)
    (x y : X)
    (hQ : ∀ ε : ℝ, 0 ≤ ε → quantizedMatrix p K Δ ε m x y ≤
      quantizedMatrix r L Δ ε m x y) :
    min (Δ*m) (K * dist (p x) (p y)) - min (Δ*m) (L * dist (r x) (r y)) ≤
      Δ * ((Fintype.card X : ℝ)-2) / ((Fintype.card X : ℝ)-1) := by
  let n : ℝ := Fintype.card X
  have hn' : 2 ≤ n := by unfold n; exact_mod_cast hn
  have hN : 0 < n-1 := by linarith only [hn']
  let d := K * dist (p x) (p y)
  let d' := L * dist (r x) (r y)
  change min (Δ*m) d - min (Δ*m) d' ≤ Δ*(n-2)/(n-1)
  rcases le_or_gt (Δ*m) d' with hm|hm
  · rw [min_eq_left hm]
    exact (sub_nonpos.mpr (min_le_left _ _)).trans
      (div_nonneg (mul_nonneg hΔ.le (sub_nonneg.mpr hn')) hN.le)
  rw [min_eq_right hm.le]
  let k := ⌊d' / Δ⌋₊
  let f := d' - Δ*k
  have hd' : 0 ≤ d' := mul_nonneg hL dist_nonneg
  have hratio : 0 ≤ d' / Δ := div_nonneg hd' hΔ.le
  have hk : k < m := by
    apply (Nat.floor_lt hratio).mpr
    rw [div_lt_iff₀ hΔ, mul_comm]
    exact hm
  have kLo : (k : ℝ) * Δ ≤ d' := (le_div_iff₀ hΔ).mp (Nat.floor_le hratio)
  have kHi : d' < ((k : ℝ)+1) * Δ :=
    (div_lt_iff₀ hΔ).mp (Nat.lt_floor_add_one _)
  have hf : 0 ≤ f := by unfold f; linarith only [kLo]
  have hf' : f < Δ := by unfold f; linarith only [kHi]
  have def_f : d' = Δ*k + f := by unfold f; ring
  have qbound (ε : ℝ) (hε : 0 ≤ ε) :
      quantizedMatrix p K Δ ε m x y ≤ ⌊(d' + 2*ε)/Δ⌋₊ := by
    exact (hQ ε hε).trans ((min_le_right _ _).trans
      (shortest_le_edge (capacity r L Δ ε) x y))
  have h₁ : min (Δ*m) d - d' ≤ Δ-f := by
    have hb := qbound (Δ/2) (by positivity)
    rw [show (d' + 2*(Δ/2))/Δ = d'/Δ + 1 by field_simp,
        Nat.floor_add_one hratio] at hb
    have hu : (quantizedMatrix p K Δ (Δ/2) m x y : ℝ) ≤ (k:ℝ)+1 := by
      exact_mod_cast hb
    have ha : min (Δ*m) d ≤ Δ * quantizedMatrix p K Δ (Δ/2) m x y :=
      (quantized_approx p m hK hΔ x y).1
    linarith only [ha, mul_le_mul_of_nonneg_left hu hΔ.le, def_f]
  have h₂ : d ≤ Δ*k + (n-1)*f := by
    apply final_threshold hN (sub_pos.mpr hf')
    intro t ht ht'
    have hb : ⌊(d' + 2*(t/2))/Δ⌋₊ ≤ k := by
      apply Nat.le_of_lt_succ
      apply (Nat.floor_lt (show 0 ≤ (d' + 2*(t/2))/Δ by positivity)).mpr
      rw [div_lt_iff₀ hΔ, Nat.cast_succ]
      linarith only [def_f,ht']
    have hqm := (qbound (t/2) (by positivity)).trans hb
    unfold quantizedMatrix at hqm
    have hshort : shortest (capacity p K Δ (t/2)) x y ≤ k := by omega
    have hshort' : (shortest (capacity p K Δ (t/2)) x y : ℝ) ≤ k := by
      exact_mod_cast hshort
    have he : 2 * (t/2) ≤ Δ := by linarith only [hf,ht']
    have hpath : d ≤ Δ * shortest (capacity p K Δ (t/2)) x y +
        (n-1)*(Δ-2*(t/2)) := finite_path_estimate p hK hΔ he x y
    linarith only [hpath, mul_le_mul_of_nonneg_left hshort' hΔ.le]
  have h₃ : min (Δ*m) d - d' ≤ (n-2)*f := by
    linarith only [h₂,def_f,min_le_right (Δ*(m:ℝ)) d]
  apply (le_div_iff₀ hN).mpr
  linarith only [h₃, mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hn')]

variable [Nonempty X]

theorem finite_resolution (p : X → A) (r : X → B) (m : ℕ)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hΔ : 0 < Δ) (hn : 2 ≤ Fintype.card X)
    (he : ∀ b : X → ℕ, (∀ z, b z ≤ m) → error p (level Δ b) K = error r (level Δ b) L)
    (x y : X) :
    |min (Δ*m) (K * dist (p x) (p y)) - min (Δ*m) (L * dist (r x) (r y))| ≤
      Δ * ((Fintype.card X : ℝ)-2) / ((Fintype.card X : ℝ)-1) := by
  have h := (quantized_profile_eq_iff p r m hK hL hΔ).mp he
  exact abs_sub_le_iff.mpr
    ⟨resolution_one_pair p r m hK hL hΔ hn x y (fun ε hε => (h ε hε x y).le),
      resolution_one_pair r p m hL hK hΔ hn x y (fun ε hε => (h ε hε x y).ge)⟩

end ShadeInfo.Lip
