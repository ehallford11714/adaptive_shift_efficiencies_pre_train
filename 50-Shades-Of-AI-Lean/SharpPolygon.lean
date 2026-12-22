import SharpBasic
import Mathlib.Tactic.Module

/-!
# Exact interpolation of finite calibration data

The numerator of a chord discrepancy is separately affine in each of the
three graph points. Inserting one point on a linear piece therefore preserves
the weighted discrepancy bounds. Three insertions suffice for any test.
-/
namespace Sharp
open Set
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Polygon

/-- No knot strictly between the two endpoints. A single knot is allowed. -/
def Edge (s : Finset ℝ) (p q : ℝ) : Prop :=
  p ∈ s ∧ q ∈ s ∧ ∀ r ∈ s, r ≤ p ∨ q ≤ r

/-- A pair bracketing a point strictly interior to the span but off the knots. -/
theorem bracket {s : Finset ℝ} {a b x : ℝ} (ha : a ∈ s) (hb : b ∈ s)
    (hx : x ∈ Icc a b) (hn : x ∉ s) :
    ∃ p q, Edge s p q ∧ p < x ∧ x < q := by
  let l := s.filter (fun r => r ≤ x)
  let u := s.filter (fun r => x ≤ r)
  have hl : l.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha,hx.1⟩⟩
  have hu : u.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hb,hx.2⟩⟩
  have hp := Finset.mem_filter.mp (l.max'_mem hl)
  have hq := Finset.mem_filter.mp (u.min'_mem hu)
  refine ⟨l.max' hl, u.min' hu, ⟨hp.1,hq.1,?_⟩, ?_, ?_⟩
  · intro r hr
    rcases le_total r x with h|h
    · exact Or.inl (l.le_max' r (Finset.mem_filter.mpr ⟨hr,h⟩))
    · exact Or.inr (u.min'_le r (Finset.mem_filter.mpr ⟨hr,h⟩))
  · exact lt_of_le_of_ne hp.2 (fun h => hn (h ▸ hp.1))
  · exact lt_of_le_of_ne hq.2 (fun h => hn (h.symm ▸ hq.1))

theorem unique_left {s : Finset ℝ} {p q r z x : ℝ}
    (h : Edge s p q) (g : Edge s r z) (hp : p < x) (hq : x < q)
    (hr : r < x) (hz : x < z) : p = r := by
  exact le_antisymm ((g.2.2 p h.1).resolve_right (not_le_of_gt (hp.trans hz)))
    ((h.2.2 r g.1).resolve_right (not_le_of_gt (hr.trans hq)))

theorem unique_right {s : Finset ℝ} {p q r z x : ℝ}
    (h : Edge s p q) (g : Edge s r z) (hp : p < x) (hq : x < q)
    (hr : r < x) (hz : x < z) : q = z := by
  exact le_antisymm ((h.2.2 z g.2.1).resolve_left (not_le_of_gt (hp.trans hz)))
    ((g.2.2 q h.2.1).resolve_left (not_le_of_gt (hr.trans hq)))

def segment (f : ℝ → V) (p q x : ℝ) : V :=
  f p + (x-p) • ((q-p)⁻¹ • (f q-f p))

def curve (s : Finset ℝ) (f : ℝ → V) (x : ℝ) : V := by
  classical
  exact if h : ∃ p q, Edge s p q ∧ p < x ∧ x < q then
    segment f h.choose h.choose_spec.choose x else f x

theorem data {s : Finset ℝ} (f : ℝ → V) {x : ℝ} (hx : x ∈ s) :
    curve s f x = f x := by
  have hn : ¬ ∃ p q, Edge s p q ∧ p < x ∧ x < q := by
    rintro ⟨p,q,h,hp,hq⟩
    exact (not_le_of_gt hq) ((h.2.2 x hx).resolve_left (not_le_of_gt hp))
  rw [curve, dif_neg hn]

theorem on_edge {s : Finset ℝ} (f : ℝ → V) {p q x : ℝ} (h : Edge s p q)
    (hx : x ∈ Icc p q) : curve s f x = segment f p q x := by
  obtain ⟨hpx,hxq⟩ := hx
  rcases hpx.eq_or_lt with rfl|hpx
  · rw [data f h.1]
    simp [segment]
  rcases hxq.eq_or_lt with rfl|hxq
  · rw [data f h.2.1]
    simp [segment, smul_inv_smul₀ (sub_ne_zero.mpr hpx.ne')]
  have e : ∃ a b, Edge s a b ∧ a < x ∧ x < b := ⟨p,q,h,hpx,hxq⟩
  have i := e.choose_spec.choose_spec
  have l := unique_left i.1 h i.2.1 i.2.2 hpx hxq
  have r := unique_right i.1 h i.2.1 i.2.2 hpx hxq
  rw [curve, dif_pos e, r, l]

theorem continuous_span {s : Finset ℝ} (f : ℝ → V) {a b : ℝ} (ha : a ∈ s)
    (hb : b ∈ s) : ContinuousOn (curve s f) (Icc a b) := by
  let pairs := {w : ℝ × ℝ | Edge s w.1 w.2}
  have hp : pairs.Finite :=
    (s.finite_toSet.prod s.finite_toSet).subset fun _ h => ⟨h.1,h.2.1⟩
  letI : Finite pairs := hp.to_subtype
  let cover : pairs → Set ℝ := fun i => Icc i.val.1 i.val.2
  have hc : ∀ i, ContinuousOn (curve s f) (cover i) := by
    intro i
    have hs : Continuous (segment f i.val.1 i.val.2) :=
      continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
    exact hs.continuousOn.congr fun _ hx => on_edge f i.property hx
  apply ((locallyFinite_of_finite cover).continuousOn_iUnion (fun _ => isClosed_Icc) hc).mono
  intro x hx
  apply mem_iUnion.mpr
  by_cases hn : x ∈ s
  · exact ⟨⟨(x,x),hn,hn,fun r _ => le_total r x⟩,le_rfl,le_rfl⟩
  obtain ⟨p,q,h,hl,hr⟩ := bracket ha hb hx hn
  exact ⟨⟨(p,q),h⟩,hl.le,hr.le⟩

/-- Chord residual multiplied by the length of its parameter interval. -/
def det (g : ℝ → V) (x y z : ℝ) :=
  (z-x) • g y - ((z-y) • g x + (y-x) • g z)

def Bound (s : Finset ℝ) (g : ℝ → V) (δ : ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≤ y → y ≤ z →
    ‖det g x y z‖ ≤ (z-x)*δ

theorem scaled (g : ℝ → V) {x y z δ : ℝ} (hxz : x < z) :
    ‖det g x y z‖ ≤ (z-x)*δ ↔
    ‖g y - ((1 - (y-x)/(z-x)) • g x + ((y-x)/(z-x)) • g z)‖ ≤ δ := by
  have hp : 0 < z-x := sub_pos.mpr hxz
  have e : (z-x) • (g y - ((1 - (y-x)/(z-x)) • g x +
      ((y-x)/(z-x)) • g z)) = det g x y z := by
    rw [smul_sub, smul_add, smul_smul, smul_smul, mul_sub, mul_one, mul_div_cancel₀ _ hp.ne',
      show z - x - (y-x) = z-y by ring]
    rfl
  rw [← e, norm_smul_of_nonneg hp.le, mul_le_mul_iff_of_pos_left hp]

theorem start (s : Finset ℝ) (f : ℝ → V) {δ : ℝ}
    (hδ : 0 ≤ δ) (hf : Defect (s : Set ℝ) f δ) : Bound s (curve s f) δ := by
  intro x hx y hy z hz hl hr
  unfold det
  rw [data f hx, data f hy, data f hz]
  change ‖det f x y z‖ ≤ _
  rcases (hl.trans hr).eq_or_lt with h|h
  · have he := le_antisymm hl (hr.trans h.ge)
    subst z
    subst y
    simp [det]
  apply (scaled f h).mpr
  rcases hl.eq_or_lt with hxy|hxy
  · subst y
    simp [hδ]
  rcases hr.eq_or_lt with hyz|hyz
  · subst y
    simp [hδ, div_self (sub_ne_zero.mpr h.ne')]
  exact hf x hx y hy z hz hxy hyz

/-- A bound for a positive linear combination of two residuals. -/
theorem blend_bound {p q x A B C : ℝ} {a b c : V}
    (hl : p < x) (hr : x < q) (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B)
    (h : (q-p) • c = (q-x) • a + (x-p) • b)
    (e : (q-p)*C = (q-x)*A + (x-p)*B) : ‖c‖ ≤ C := by
  have hq : 0 < q-p := sub_pos.mpr (hl.trans hr)
  apply (mul_le_mul_iff_of_pos_left hq).mp
  rw [← norm_smul_of_nonneg hq.le _, h, e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul_of_nonneg (sub_nonneg.mpr hr.le)]
    exact mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hr.le)
  · rw [norm_smul_of_nonneg (sub_nonneg.mpr hl.le)]
    exact mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hl.le)

theorem add_point {s T : Finset ℝ} (f : ℝ → V) {δ t a b : ℝ} (hδ : 0 ≤ δ)
    (h : Bound T (curve s f) δ) (hsub : s ⊆ T)
    (ha : a ∈ s) (hb : b ∈ s) (ht : t ∈ Icc a b) :
    Bound (insert t T) (curve s f) δ := by
  by_cases hn : t ∈ T
  · rwa [Finset.insert_eq_of_mem hn]
  have hs : t ∉ s := fun he => hn (hsub he)
  obtain ⟨P,Q,E,u,v⟩ := bracket ha hb ht hs
  obtain ⟨p,q,e,l,r⟩ := bracket (hsub ha) (hsub hb) ht hn
  have hp : P ≤ p := (e.2.2 P (hsub E.1)).resolve_right (not_le_of_gt (u.trans r))
  have hq : q ≤ Q := (e.2.2 Q (hsub E.2.1)).resolve_left (not_le_of_gt (l.trans v))
  have g₁ := on_edge f E (show p ∈ Icc P Q from ⟨hp, (l.trans v).le⟩)
  have g₂ := on_edge f E (show t ∈ Icc P Q from ⟨u.le,v.le⟩)
  have g₃ := on_edge f E (show q ∈ Icc P Q from ⟨(u.trans r).le,hq⟩)
  intro x hx y hy z hz hxy hyz
  rcases hxy.eq_or_lt with eq|hxy
  · subst x
    simpa [det] using mul_nonneg (sub_nonneg.mpr hyz) hδ
  rcases hyz.eq_or_lt with eq|hyz
  · subst z
    simpa [det] using mul_nonneg (sub_nonneg.mpr hxy.le) hδ
  rcases Finset.mem_insert.mp hx with rfl|tx
  · have oldy := (Finset.mem_insert.mp hy).resolve_left hxy.ne'
    have oldz := (Finset.mem_insert.mp hz).resolve_left (hxy.trans hyz).ne'
    have qy := (e.2.2 y oldy).resolve_left (not_le_of_gt (l.trans hxy))
    apply blend_bound l r
      (h _ e.1 _ oldy _ oldz ((l.trans r).le.trans qy) hyz.le)
      (h _ e.2.1 _ oldy _ oldz qy hyz.le)
    · unfold det
      rw [g₁,g₂,g₃]
      unfold segment
      module
    · ring
  rcases Finset.mem_insert.mp hy with rfl|ty
  · have oldz := (Finset.mem_insert.mp hz).resolve_left hyz.ne'
    have xp := (e.2.2 x tx).resolve_right (not_le_of_gt (hxy.trans r))
    have qz := (e.2.2 z oldz).resolve_left (not_le_of_gt (l.trans hyz))
    apply blend_bound l r
      (h _ tx _ e.1 _ oldz xp ((l.trans r).le.trans qz))
      (h _ tx _ e.2.1 _ oldz (xp.trans (l.trans r).le) qz)
    · unfold det
      rw [g₁,g₂,g₃]
      unfold segment
      module
    · ring
  rcases Finset.mem_insert.mp hz with rfl|tz
  · have yp := (e.2.2 y ty).resolve_right (not_le_of_gt (hyz.trans r))
    apply blend_bound l r
      (h _ tx _ ty _ e.1 hxy.le yp)
      (h _ tx _ ty _ e.2.1 hxy.le (yp.trans (l.trans r).le))
    · unfold det
      rw [g₁,g₂,g₃]
      unfold segment
      module
    · ring
  exact h _ tx _ ty _ tz hxy.le hyz.le

theorem span_bound {s : Finset ℝ} (f : ℝ → V) {δ a b : ℝ} (hδ : 0 ≤ δ)
    (hf : Defect (s : Set ℝ) f δ) (ha : a ∈ s) (hb : b ∈ s) :
    Defect (Icc a b) (curve s f) δ := by
  intro x hx y hy z hz hxy hyz
  have h1 := add_point f hδ (start s f hδ hf) (Finset.Subset.refl _) ha hb hx
  have hi : s ⊆ insert x s := Finset.subset_insert _ _
  have h2 := add_point f hδ h1 hi ha hb hy
  have h3 := add_point f hδ h2 (hi.trans (Finset.subset_insert _ _)) ha hb hz
  apply (scaled _ (hxy.trans hyz)).mp
  exact h3 x (by simp) y (by simp) z (by simp) hxy.le hyz.le
end Polygon

/-- Continuous extension, constant off the knot span, with no increase in
    the worst chord error on that span. -/
theorem polygon (s : Finset ℝ) (f : ℝ → V) {δ : ℝ} (hδ : 0 ≤ δ)
    (hf : Defect (s : Set ℝ) f δ) :
    ∃ g : ℝ → V, Continuous g ∧ Set.EqOn g f (s : Set ℝ) ∧
      ∀ a ∈ s, ∀ b ∈ s, Defect (Set.Icc a b) g δ := by
  by_cases hs : s.Nonempty
  · let m := s.min' hs
    let M := s.max' hs
    have hm : m ∈ s := s.min'_mem hs
    have hM : M ∈ s := s.max'_mem hs
    have le : m ≤ M := s.min'_le _ hM
    let clip : ℝ → ℝ := fun x => min (max m x) M
    have hc : Continuous clip := (continuous_const.max continuous_id).min continuous_const
    have hi : ∀ x, clip x ∈ Icc m M :=
      fun _ => ⟨le_min (le_max_left _ _) le, min_le_right _ _⟩
    have e : ∀ x ∈ Icc m M, clip x = x := by
      intro x hx
      exact (congrArg (fun r => min r M) (max_eq_right hx.1)).trans (min_eq_left hx.2)
    refine ⟨Polygon.curve s f ∘ clip,
      (Polygon.continuous_span f hm hM).comp_continuous hc hi, ?_, ?_⟩
    · intro x hx
      rw [Function.comp_apply, e x ⟨s.min'_le _ hx, s.le_max' _ hx⟩, Polygon.data f hx]
    · intro a ha b hb x hx y hy z hz l r
      have sub : Icc a b ⊆ Icc m M := Icc_subset_Icc (s.min'_le _ ha) (s.le_max' _ hb)
      simp only [Function.comp_apply, e x (sub hx), e y (sub hy), e z (sub hz)]
      exact Polygon.span_bound f hδ hf ha hb x hx y hy z hz l r
  · have emp := Finset.not_nonempty_iff_eq_empty.mp hs
    exact ⟨fun _ => 0, continuous_const, by simp [emp], by simp [emp]⟩

end
end Sharp
