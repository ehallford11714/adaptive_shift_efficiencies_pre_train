import SharpValues
import SharpTopology

/-!
# Two equivalent norms modulo affine curves

Curves are represented by functions on ℝ continuous on the unit interval.
The quotient forgets both the affine part on this interval and any choices
made outside it. We keep the two quotient norms explicit so that neither
is made the default norm by a global instance.
-/

noncomputable section
set_option autoImplicit false
namespace Sharp
open Set Filter Topology

local notation "I" => Icc (0 : ℝ) 1
variable {d : ℕ} {f : ℝ → Space d}

theorem D_le_two_E (hf : ContinuousOn f I) : D f ≤ 2 * E f := by
  obtain ⟨a,b,h⟩ := fit_E hf
  apply (D_le_iff hf).mpr
  simpa only [zero_add] using
    (line_defect_zero (s := I) a b).perturb (g := f) h

theorem E_le_D (hf : ContinuousOn f I) : E f ≤ D f := by
  simpa only [one_mul] using (good_iff_values zero_le_one).mp (good_one d) f hf

theorem error_bounds (hf : ContinuousOn f I) : D f / 2 ≤ E f ∧ E f ≤ D f :=
  ⟨by linarith only [D_le_two_E hf], E_le_D hf⟩

/-- Representatives of continuous calibration curves on the unit interval. -/
def curves (d : ℕ) : Submodule ℝ (ℝ → Space d) where
  carrier := {f | ContinuousOn f I}
  zero_mem' := continuousOn_const
  add_mem' := fun hf hg => ContinuousOn.add hf hg
  smul_mem' := fun r _ hf => ContinuousOn.const_smul hf r

theorem curve_continuous (x : curves d) : ContinuousOn x.val I := x.property

theorem E_zero_iff_line (hf : ContinuousOn f I) :
    E f = 0 ↔ ∃ a b, ∀ t ∈ I, f t = a + t • b := by
  constructor
  · intro h
    obtain ⟨a,b,he⟩ := (E_le_iff hf).mp h.le
    exact ⟨a,b,fun t ht => sub_eq_zero.mp (norm_le_zero_iff.mp (he t ht))⟩
  · rintro ⟨a,b,h⟩
    refine le_antisymm ((E_le_iff hf).mpr ⟨a,b,?_⟩) (E_nonneg f)
    intro t ht
    rw [h t ht, sub_self, norm_zero]

/-- The seminorm of uniform error from the best affine fit. -/
def Esemi (d : ℕ) : Seminorm ℝ (curves d) :=
  Seminorm.ofSMulLE (fun x => E x.val)
    ((E_zero_iff_line (curve_continuous 0)).mpr ⟨0,0,by simp⟩)
    (fun x y => (E_le_iff (curve_continuous (x+y))).mpr
      ((fit_E (curve_continuous x)).add (fit_E (curve_continuous y))))
    (fun r x => by
      rw [Real.norm_eq_abs]
      exact (E_le_iff (curve_continuous (r • x))).mpr ((fit_E (curve_continuous x)).smul r))

/-- The seminorm of worst blend error. -/
def Dsemi (d : ℕ) : Seminorm ℝ (curves d) :=
  Seminorm.ofSMulLE (fun x => D x.val)
    ((E_zero_iff_D_zero (curve_continuous 0)).mp (map_zero (Esemi d)))
    (fun x y => (D_le_iff (curve_continuous (x+y))).mpr
      ((defect_D (curve_continuous x)).add (defect_D (curve_continuous y))))
    (fun r x => by
      rw [Real.norm_eq_abs]
      exact (D_le_iff (curve_continuous (r • x))).mpr ((defect_D (curve_continuous x)).smul r))

/-- The common kernel of the two seminorms. -/
def affineCurves (d : ℕ) : Submodule ℝ (curves d) where
  carrier := {x | Esemi d x = 0}
  zero_mem' := map_zero _
  add_mem' := by
    intro x y hx hy
    apply le_antisymm _ (apply_nonneg (Esemi d) (x+y))
    exact (map_add_le_add (Esemi d) x y).trans (by rw [show Esemi d x = 0 from hx,
      show Esemi d y = 0 from hy, zero_add])
  smul_mem' := by
    intro r x hx
    change Esemi d (r • x) = 0
    rw [map_smul_eq_mul, show Esemi d x = 0 from hx, mul_zero]

theorem mem_affineCurves (x : curves d) :
    x ∈ affineCurves d ↔ ∃ a b, ∀ t ∈ I, x.val t = a + t • b :=
  E_zero_iff_line (curve_continuous x)

theorem mem_affineCurves_iff_D (x : curves d) :
    x ∈ affineCurves d ↔ D x.val = 0 :=
  E_zero_iff_D_zero (curve_continuous x)

/-- The quotient of calibration curves by affine curves. -/
abbrev CurveQuot (d : ℕ) := (curves d) ⧸ affineCurves d

theorem same_coset_iff (x y : curves d) :
    (affineCurves d).mkQ x = (affineCurves d).mkQ y ↔
    ∃ a b, ∀ t ∈ I, x.val t - y.val t = a + t • b :=
  (Submodule.Quotient.eq (affineCurves d)).trans (mem_affineCurves (x-y))

section Descent
variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- Descend a seminorm that vanishes on the given submodule. -/
private def descend (p : Seminorm ℝ M) (N : Submodule ℝ M)
    (h : ∀ x ∈ N, p x = 0) : Seminorm ℝ (M ⧸ N) := by
  let q : M ⧸ N → ℝ := Quotient.lift (s := N.quotientRel) p (by
    intro x y hxy
    have hz := h (x-y) ((Submodule.quotientRel_def N).mp hxy)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp ((abs_sub_map_le_sub p x y).trans hz.le)))
  refine Seminorm.of q ?_ ?_
  · intro x y
    induction x using Submodule.Quotient.induction_on with
    | _ u =>
      induction y using Submodule.Quotient.induction_on with
      | _ v => exact map_add_le_add p u v
  · intro r x
    induction x using Submodule.Quotient.induction_on with
    | _ u => exact map_smul_eq_mul p r u

end Descent

/-- Uniform fit error on cosets. -/
def Equot (d : ℕ) : Seminorm ℝ (CurveQuot d) :=
  descend (Esemi d) (affineCurves d) (fun _ h => h)

/-- Blend defect on cosets. -/
def Dquot (d : ℕ) : Seminorm ℝ (CurveQuot d) :=
  descend (Dsemi d) (affineCurves d) (fun x => (mem_affineCurves_iff_D x).mp)

@[simp] theorem Equot_mk (x : curves d) :
    Equot d ((affineCurves d).mkQ x) = E x.val := rfl

@[simp] theorem Dquot_mk (x : curves d) :
    Dquot d ((affineCurves d).mkQ x) = D x.val := rfl

@[simp] theorem Equot_eq_zero (x : CurveQuot d) : Equot d x = 0 ↔ x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | _ u => exact (Submodule.Quotient.mk_eq_zero (affineCurves d)).symm

@[simp] theorem Dquot_eq_zero (x : CurveQuot d) : Dquot d x = 0 ↔ x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | _ u =>
    exact (mem_affineCurves_iff_D u).symm.trans
      (Submodule.Quotient.mk_eq_zero (affineCurves d)).symm

theorem quotient_bounds (x : CurveQuot d) :
    Dquot d x / 2 ≤ Equot d x ∧ Equot d x ≤ Dquot d x := by
  induction x using Submodule.Quotient.induction_on with
  | _ u => exact error_bounds (curve_continuous u)

/-- Convergence of any net to any coset agrees for the two norms. -/
theorem quotient_tendsto_iff {ι : Type*} {l : Filter ι} (x : ι → CurveQuot d)
    (a : CurveQuot d) :
    Tendsto (fun i => Dquot d (x i - a)) l (𝓝 0) ↔
    Tendsto (fun i => Equot d (x i - a)) l (𝓝 0) := by
  constructor
  · exact squeeze_zero (fun _ => apply_nonneg _ _) (fun i => (quotient_bounds (x i - a)).2)
  · intro h
    refine squeeze_zero (fun _ => apply_nonneg _ _)
      (fun i => show Dquot d (x i - a) ≤ 2 * Equot d (x i - a) from ?_) ?_
    · linarith only [(quotient_bounds (x i - a)).1]
    · simpa only [mul_zero] using h.const_mul 2

/-- The fit norm satisfies the normed-space axioms. -/
theorem Equot_core (d : ℕ) :
    letI : Norm (CurveQuot d) := ⟨Equot d⟩
    NormedSpace.Core ℝ (CurveQuot d) := by
  letI : Norm (CurveQuot d) := ⟨Equot d⟩
  exact ⟨⟨apply_nonneg (Equot d), map_smul_eq_mul (Equot d),
    map_add_le_add (Equot d)⟩, Equot_eq_zero⟩

/-- The defect norm satisfies the normed-space axioms. -/
theorem Dquot_core (d : ℕ) :
    letI : Norm (CurveQuot d) := ⟨Dquot d⟩
    NormedSpace.Core ℝ (CurveQuot d) := by
  letI : Norm (CurveQuot d) := ⟨Dquot d⟩
  exact ⟨⟨apply_nonneg (Dquot d), map_smul_eq_mul (Dquot d),
    map_add_le_add (Dquot d)⟩, Dquot_eq_zero⟩

/-- The original sharp bound is precisely the norm comparison on the quotient. -/
theorem good_iff_quotient {C : ℝ} (hc : 0 ≤ C) :
    Good d C ↔ ∀ x : CurveQuot d, Equot d x ≤ C * Dquot d x := by
  rw [good_iff_values hc]
  constructor
  · intro h x
    induction x using Submodule.Quotient.induction_on with
    | _ u => exact h u.val (curve_continuous u)
  · intro h f hf
    exact h ((affineCurves d).mkQ ⟨f,hf⟩)

private def normedTopology {M : Type*} (n : NormedAddCommGroup M) : TopologicalSpace M :=
  letI := n
  inferInstance

private theorem le_nhds_normedTopology {M : Type*} (n : NormedAddCommGroup M)
    (l : Filter M) (a : M) :
    l ≤ @nhds _ (normedTopology n) a ↔ Tendsto (fun x => ‖x-a‖) l (𝓝 0) := by
  rw [← tendsto_id']
  exact tendsto_iff_norm_sub_tendsto_zero (f := id) (b := a)

/-- The topology from the defect norm on the quotient. -/
def Dtop (d : ℕ) : TopologicalSpace (CurveQuot d) := by
  letI : Norm (CurveQuot d) := ⟨Dquot d⟩
  exact normedTopology (NormedAddCommGroup.ofCore (Dquot_core d))

/-- The topology from the uniform fit norm on the quotient. -/
def Etop (d : ℕ) : TopologicalSpace (CurveQuot d) := by
  letI : Norm (CurveQuot d) := ⟨Equot d⟩
  exact normedTopology (NormedAddCommGroup.ofCore (Equot_core d))

private theorem le_nhds_Dtop {d : ℕ} (l : Filter (CurveQuot d)) (a : CurveQuot d) :
    l ≤ @nhds _ (Dtop d) a ↔ Tendsto (fun x => Dquot d (x-a)) l (𝓝 0) := by
  letI : Norm (CurveQuot d) := ⟨Dquot d⟩
  exact le_nhds_normedTopology (NormedAddCommGroup.ofCore (Dquot_core d)) l a

private theorem le_nhds_Etop {d : ℕ} (l : Filter (CurveQuot d)) (a : CurveQuot d) :
    l ≤ @nhds _ (Etop d) a ↔ Tendsto (fun x => Equot d (x-a)) l (𝓝 0) := by
  letI : Norm (CurveQuot d) := ⟨Equot d⟩
  exact le_nhds_normedTopology (NormedAddCommGroup.ofCore (Equot_core d)) l a

/-- Both norms induce exactly the same topology. -/
theorem quotient_topology_eq (d : ℕ) : Dtop d = Etop d := by
  refine TopologicalSpace.ext_nhds fun a => eq_of_forall_le_iff fun l => ?_
  rw [le_nhds_Dtop, le_nhds_Etop]
  exact quotient_tendsto_iff id a

end Sharp
