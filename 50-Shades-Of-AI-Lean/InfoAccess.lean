import InfoLipschitz
import Shading

/-!
# Accessibility of a task through a deterministic reading

On a finite nonempty population, `err` is the worst distance over the states.
The infimum `risk` is interpreted only for nonempty decoder families. These
families can be infinite, and a risk of zero need not be attained.

The order on all task risks is characterized exactly by testing predictions
of one decoder family against the other. The argument includes positive
tolerances and does not require minimizers or a finite decoder set.
-/

noncomputable section
set_option autoImplicit false
namespace ShadeInfo.Access

variable {X A B Y : Type*} [PseudoMetricSpace Y]

def err (p : X → A) (q : X → Y) (g : A → Y) : ℝ :=
  ⨆ x, dist (q x) (g (p x))

def risk (p : X → A) (q : X → Y) (F : Set (A → Y)) : ℝ :=
  sInf (err p q '' F)

variable [Finite X] [Nonempty X]
variable {p : X → A} {s : X → B} {q r : X → Y}
  {F : Set (A → Y)} {G : Set (B → Y)} {δ : ℝ}

omit [Nonempty X] in
theorem dist_le_err (p : X → A) (q : X → Y) (g : A → Y) (x : X) :
    dist (q x) (g (p x)) ≤ err p q g :=
  le_ciSup (Set.finite_range (fun z => dist (q z) (g (p z)))).bddAbove x

theorem err_le_iff (p : X → A) (q : X → Y) (g : A → Y) {δ : ℝ} :
    err p q g ≤ δ ↔ ∀ x, dist (q x) (g (p x)) ≤ δ :=
  ⟨fun h x => (dist_le_err p q g x).trans h, fun h => ciSup_le h⟩

theorem err_nonneg (p : X → A) (q : X → Y) (g : A → Y) : 0 ≤ err p q g :=
  dist_nonneg.trans (dist_le_err p q g (Classical.arbitrary X))

theorem risk_nonneg (p : X → A) (q : X → Y) (F : Set (A → Y)) :
    0 ≤ risk p q F := by
  apply Real.sInf_nonneg
  rintro _ ⟨g, _, rfl⟩
  exact err_nonneg p q g

theorem risk_le_err (p : X → A) (q : X → Y) {g : A → Y} (hg : g ∈ F) :
    risk p q F ≤ err p q g := by
  apply csInf_le _ (Set.mem_image_of_mem _ hg)
  refine ⟨0, ?_⟩
  rintro _ ⟨f, _, rfl⟩
  exact err_nonneg p q f

theorem le_risk_iff (hF : F.Nonempty) :
    δ ≤ risk p q F ↔ ∀ g ∈ F, δ ≤ err p q g := by
  constructor
  · exact fun h _ hg => h.trans (risk_le_err p q hg)
  · intro h
    apply le_csInf (hF.image _)
    rintro _ ⟨f, hf, rfl⟩
    exact h f hf

theorem risk_eq_zero_of_exact (p : X → A) {g : A → Y} (hg : g ∈ F) :
    risk p (g ∘ p) F = 0 := by
  refine le_antisymm ((risk_le_err p _ hg).trans ?_) (risk_nonneg _ _ _)
  exact (err_le_iff _ _ _).2 fun x => by simp

theorem risk_mono {F' : Set (A → Y)} (hF : F.Nonempty) (h : F ⊆ F') :
    risk p q F' ≤ risk p q F :=
  (le_risk_iff hF).2 fun _ hg => risk_le_err p q (h hg)

/-- Distance to a prediction family is 1-Lipschitz in the target. -/
theorem risk_le_add (hF : F.Nonempty) (h : ∀ x, dist (q x) (r x) ≤ δ) :
    risk p q F ≤ risk p r F + δ := by
  apply sub_le_iff_le_add.mp
  apply (le_risk_iff hF).mpr
  intro g hg
  apply sub_le_iff_le_add.mpr
  apply (risk_le_err p q hg).trans
  apply (err_le_iff p q g).mpr
  intro x
  have ha := (dist_triangle (q x) (r x) (g (p x))).trans
    (add_le_add (h x) (dist_le_err p r g x))
  rwa [add_comm] at ha

theorem risk_stable (hF : F.Nonempty) (h : ∀ x, dist (q x) (r x) ≤ δ) :
    |risk p q F - risk p r F| ≤ δ := by
  apply abs_sub_le_iff.mpr
  exact ⟨sub_le_iff_le_add.mpr (by rw [add_comm]; exact risk_le_add hF h),
    sub_le_iff_le_add.mpr (by rw [add_comm]; exact risk_le_add hF (fun x => by
      rw [dist_comm]; exact h x))⟩

/-- Uniform comparison across every task is equivalent to comparison on
the prediction traces of G. In particular, closure suffices at tolerance zero. -/
theorem risk_comparison_iff (hF : F.Nonempty) (hG : G.Nonempty) :
    (∀ q : X → Y, risk p q F ≤ risk s q G + δ) ↔
      ∀ g ∈ G, risk p (g ∘ s) F ≤ δ := by
  constructor
  · intro h g hg
    simpa only [risk_eq_zero_of_exact s hg, zero_add] using h (g ∘ s)
  · intro h q
    apply sub_le_iff_le_add.mp
    apply (le_risk_iff hG).mpr
    intro g hg
    apply sub_le_iff_le_add.mpr
    have h₁ : risk p q F ≤ risk p (g ∘ s) F + err s q g :=
      risk_le_add hF (dist_le_err s q g)
    exact h₁.trans ((add_le_add_right (h g hg) _).trans_eq (add_comm _ _))

theorem risk_simulate (hG : G.Nonempty)
    (h : ∀ g ∈ G, ∃ f ∈ F, ∀ x, dist (g (s x)) (f (p x)) ≤ δ) (q : X → Y) :
    risk p q F ≤ risk s q G + δ := by
  obtain ⟨g,hg⟩ := hG
  have hG : G.Nonempty := ⟨g,hg⟩
  obtain ⟨f,hf,_⟩ := h g hg
  apply (risk_comparison_iff (p := p) (s := s) ⟨f,hf⟩ hG).mpr _ q
  intro j hj
  obtain ⟨i,hi,he⟩ := h j hj
  exact (risk_le_err p _ hi).trans ((err_le_iff _ _ _).mpr he)

/-- Pullback along a translation must preserve the decoder budget. -/
theorem risk_precomp (T : A → B) (hs : s = T ∘ p) (hG : G.Nonempty)
    (h : ∀ g ∈ G, g ∘ T ∈ F) (q : X → Y) : risk p q F ≤ risk s q G := by
  have H : ∀ g ∈ G, ∃ f ∈ F, ∀ x, dist (g (s x)) (f (p x)) ≤ 0 :=
    fun g hg => ⟨g ∘ T,h g hg,fun x => by simp [hs]⟩
  simpa only [add_zero] using risk_simulate hG H q

theorem risk_transport (e : A ≃ B) (p : X → A) (q : X → Y) (hF : F.Nonempty) :
    risk (e ∘ p) q ((fun f => f ∘ e.symm) '' F) = risk p q F := by
  apply le_antisymm
  · exact risk_precomp (F := (fun f => f ∘ e.symm) '' F) e.symm (funext fun x => (e.symm_apply_apply (p x)).symm)
      hF (fun f hf => ⟨f,hf,rfl⟩) q
  · apply risk_precomp e rfl (hF.image _) _ q
    rintro _ ⟨f,hf,rfl⟩
    simpa only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using hf

/-- Pointwise error of an approximate translation times an upper Lipschitz
constant bounds the regression penalty for every task. -/
theorem risk_approx_precomp [PseudoMetricSpace B] (T : A → B) (hG : G.Nonempty)
    (h : ∀ g ∈ G, g ∘ T ∈ F) (hT : ∀ x, dist (s x) (T (p x)) ≤ δ)
    {K : ℝ} (hK : 0 ≤ K)
    (hL : ∀ g ∈ G, ∀ u v, dist (g u) (g v) ≤ K * dist u v) (q : X → Y) :
    risk p q F ≤ risk s q G + K * δ :=
  risk_simulate hG (fun g hg =>
    ⟨g ∘ T, h g hg, fun x =>
      (hL g hg (s x) (T (p x))).trans (mul_le_mul_of_nonneg_left (hT x) hK)⟩) q

theorem fiber_lower (hF : F.Nonempty) {x y : X} (hxy : p x = p y) :
    dist (q x) (q y) / 2 ≤ risk p q F := by
  apply (le_risk_iff hF).mpr
  intro g _
  have h := dist_le_err p q g y
  rw [← hxy, dist_comm] at h
  linarith [dist_triangle (q x) (g (p x)) (q y), dist_le_err p q g x]

section Exact

variable {Z : Type*} [MetricSpace Z]

theorem unrestricted_zero_iff (p : X → A) (q : X → Z) :
    risk p q Set.univ = 0 ↔ Shading.Refines p q := by
  letI : Nonempty Z := ⟨q (Classical.arbitrary X)⟩
  constructor
  · intro h x y hxy
    have ha := fiber_lower (q := q) (F := Set.univ) Set.univ_nonempty hxy
    rw [h] at ha
    exact dist_le_zero.mp (by linarith)
  · intro h
    obtain ⟨g,rfl⟩ := (Function.factorsThrough_iff (f := p) q).mp h
    exact risk_eq_zero_of_exact _ (Set.mem_univ g)

end Exact

/-- The entire family of unrestricted real task errors recovers the
refinement order. Indicator functions already suffice in the reverse proof. -/
theorem risk_order_iff_refines (p : X → A) (s : X → B) :
    (∀ q : X → ℝ, risk p q Set.univ ≤ risk s q Set.univ) ↔ Shading.Refines p s := by
  classical
  constructor
  · intro h x y hxy
    by_contra hne
    let g : B → ℝ := fun b => if b = s x then 0 else 1
    have he : risk p (g ∘ s) Set.univ = 0 :=
      le_antisymm ((h (g ∘ s)).trans_eq (risk_eq_zero_of_exact s (Set.mem_univ g)))
        (risk_nonneg _ _ _)
    have ha := (unrestricted_zero_iff p (g ∘ s)).mp he x y hxy
    simp [g,Ne.symm hne] at ha
  · intro h q
    letI : Nonempty B := ⟨s (Classical.arbitrary X)⟩
    obtain ⟨T,hs⟩ := (Function.factorsThrough_iff (f := p) s).mp h
    exact risk_precomp T hs Set.univ_nonempty (fun _ _ => Set.mem_univ _) q

omit [Finite X] in
/-- Bridge to the half-peak formula for a Lipschitz decoder budget. -/
theorem risk_lip_eq [Fintype X] [PseudoMetricSpace A]
    (p : X → A) (q : X → ℝ) {K : ℝ} (hK : 0 ≤ K) :
    risk p q {g | Lip.IsDecoder K g} = Lip.error p q K := by
  obtain ⟨g,hg,hh⟩ := Lip.fits_error p q hK
  apply le_antisymm
  · have hg' : g ∈ {g | Lip.IsDecoder K g} := hg
    apply (risk_le_err p q hg').trans
    apply (err_le_iff _ _ _).mpr
    exact fun x => by rw [Real.dist_eq]; exact hh x
  · apply (le_risk_iff ⟨g,hg⟩).mpr
    intro f hf
    apply (Lip.error_le_iff p q hK).mpr
    exact ⟨f,hf,fun x => by rw [← Real.dist_eq]; exact dist_le_err p q f x⟩

end ShadeInfo.Access
