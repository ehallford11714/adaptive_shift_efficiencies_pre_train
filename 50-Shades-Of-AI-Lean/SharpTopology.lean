import SharpContact

/-!
# Stability of defect and fit thresholds

Both sublevels are convex. They are closed even under pointwise limits
on the observation set, using finite dimensionality for the fit. The
perturbation bounds are stated directly for thresholds, so no boundedness
of the functions outside the observation set is required.
-/

set_option autoImplicit false

namespace Sharp
open Set Filter Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {f g : ℝ → V} {s : Set ℝ} {r ε : ℝ}

private theorem ball_combo {a b : ℝ} {x y : V}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖a • x + b • y‖ ≤ r := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb]
  calc
    _ ≤ a * r + b * r :=
      add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = r := by rw [← add_mul, hab, one_mul]

/-- Changing all readings by at most ε changes the defect by at most 2ε. -/
theorem Defect.perturb (hf : Defect s f r) (h : ∀ t ∈ s, ‖g t - f t‖ ≤ ε) :
    Defect s g (r + 2 * ε) := by
  intro x hx y hy z hz hxy hyz
  let w := (y-x)/(z-x)
  have hw : 0 ≤ w := div_nonneg (by linarith) (by linarith)
  have hw' : w ≤ 1 := (div_le_one (by linarith : 0 < z - x)).mpr (by linarith)
  have hb := ball_combo (sub_nonneg.mpr hw') hw (sub_add_cancel 1 w) (h x hx) (h z hz)
  have hid :
      g y - ((1-w) • g x + w • g z) =
        (f y - ((1-w) • f x + w • f z)) +
        ((g y - f y) - ((1-w) • (g x - f x) + w • (g z - f z))) := by module
  change ‖g y - ((1-w) • g x + w • g z)‖ ≤ _
  rw [hid]
  refine (norm_add_le _ _).trans (add_le_add (hf x hx y hy z hz hxy hyz) ?_)
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h y hy) hb)

/-- Keeping the same affine line increases the error threshold by at most ε. -/
theorem Fit.perturb (hf : Fit s f r) (h : ∀ t ∈ s, ‖g t - f t‖ ≤ ε) :
    Fit s g (r + ε) := by
  obtain ⟨a,b,H⟩ := hf
  refine ⟨a,b,fun t ht => ?_⟩
  rw [add_comm r, ← sub_add_sub_cancel (g t) (f t) (a + t • b)]
  exact (norm_add_le _ _).trans (add_le_add (h t ht) (H t ht))

theorem convex_defect (s : Set ℝ) (r : ℝ) :
    Convex ℝ {f : ℝ → V | Defect s f r} := by
  intro f hf g hg a b ha hb hab x hx y hy z hz hxy hyz
  simp only [Pi.add_apply, Pi.smul_apply]
  let w := (y-x)/(z-x)
  have HI : (a • f y + b • g y) -
      ((1-w) • (a • f x + b • g x) + w • (a • f z + b • g z)) =
      a • (f y - ((1-w) • f x + w • f z)) +
      b • (g y - ((1-w) • g x + w • g z)) := by module
  rw [HI]
  exact ball_combo ha hb hab (hf x hx y hy z hz hxy hyz) (hg x hx y hy z hz hxy hyz)

theorem convex_fit (s : Set ℝ) (r : ℝ) :
    Convex ℝ {f : ℝ → V | Fit s f r} := by
  intro f hf g hg a b ha hb hab
  obtain ⟨p,q,hf⟩ := hf
  obtain ⟨c,d,hg⟩ := hg
  refine ⟨a • p + b • c, a • q + b • d, fun t ht => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply]
  have HI : a • f t + b • g t - (a • p + b • c + t • (a • q + b • d)) =
      a • (f t - (p + t • q)) + b • (g t - (c + t • d)) := by module
  rw [HI]
  exact ball_combo ha hb hab (hf t ht) (hg t ht)

variable {ι : Type*} {F : ι → ℝ → V} {p : Filter ι} [p.NeBot]

/-- Pointwise convergence on the observed set suffices for the defect threshold. -/
theorem defect_pointwise_limit (h : ∀ᶠ i in p, Defect s (F i) r)
    (hl : ∀ t ∈ s, Tendsto (fun i => F i t) p (𝓝 (f t))) : Defect s f r := by
  intro x hx y hy z hz hxy hyz
  let w := (y - x) / (z - x)
  have hc := ((hl y hy).sub (((hl x hx).const_smul (1-w)).add
      ((hl z hz).const_smul w))).norm
  exact le_of_tendsto hc (h.mono fun _ H => H x hx y hy z hz hxy hyz)

theorem defect_uniform_limit (h : ∀ᶠ i in p, Defect s (F i) r)
    (hl : TendstoUniformlyOn F f p s) : Defect s f r :=
  defect_pointwise_limit h (fun _ ht => hl.tendsto_at ht)

theorem isClosed_defect (s : Set ℝ) (r : ℝ) :
    IsClosed {f : ℝ → V | Defect s f r} := by
  apply isClosed_iff_forall_filter.mpr
  intro f q hq hs hl
  apply defect_pointwise_limit (F := id) (p := q)
  · exact le_principal_iff.mp hs
  · intro t _
    exact (continuous_apply t).continuousAt.mono_left hl

variable [FiniteDimensional ℝ V]

/-- For any finite set of observations, pointwise convergence transfers a fit
with arbitrarily small slack. The finite-contact theorem first removes the
restriction on observations, then compactness removes the slack. -/
theorem fit_pointwise_limit (h : ∀ᶠ i in p, Fit (Icc 0 1) (F i) r)
    (hl : ∀ t ∈ Icc (0:ℝ) 1, Tendsto (fun i => F i t) p (𝓝 (f t))) :
    Fit (Icc 0 1) f r := by
  let I := Icc (0:ℝ) 1
  have hmore : ∀ q ∈ Ioi r, Fit I f q := by
    intro q hq
    have hq' : r < q := hq
    let i₀ : I := ⟨0, left_mem_Icc.mpr zero_le_one⟩
    let i₁ : I := ⟨1, right_mem_Icc.mpr zero_le_one⟩
    suffices ∃ a b : V, ∀ i : I, ‖f i - (a + (i:ℝ) • b)‖ ≤ q by
      obtain ⟨a,b,H⟩ := this
      exact ⟨a,b,fun t ht => H ⟨t,ht⟩⟩
    apply (affine_fit_iff_small (fun i : I => (i:ℝ)) (fun i => f i) q i₀ i₁ rfl rfl).mpr
    intro J _
    have near : ∀ᶠ j in p, ∀ i ∈ J, ‖f i - F j i‖ < q - r := by
      apply (eventually_all_finset J).mpr
      intro i _
      have ht := (tendsto_const_nhds (x := f i) |>.sub (hl i i.property)).norm
      exact ht.eventually_lt_const (by simp [sub_pos.mpr hq'])
    obtain ⟨j, ⟨a,b,hfit⟩, hnear⟩ := (h.and near).exists
    refine ⟨a,b,fun i hi => ?_⟩
    calc
      ‖f i - (a + (i:ℝ) • b)‖ =
          ‖(f i - F j i) + (F j i - (a + (i:ℝ) • b))‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖f i - F j i‖ + ‖F j i - (a + (i:ℝ) • b)‖ := norm_add_le _ _
      _ ≤ q := by linarith [hnear i hi, hfit i i.property]
  obtain ⟨a,b,H⟩ := fit_all_thresholds f (Ioi r) nonempty_Ioi hmore
  exact ⟨a,b,fun t ht => le_of_forall_gt_imp_ge_of_dense fun q hq => H q hq t ht⟩

theorem fit_uniform_limit (h : ∀ᶠ i in p, Fit (Icc 0 1) (F i) r)
    (hl : TendstoUniformlyOn F f p (Icc 0 1)) : Fit (Icc 0 1) f r :=
  fit_pointwise_limit h (fun _ ht => hl.tendsto_at ht)

theorem isClosed_fit (r : ℝ) : IsClosed {f : ℝ → V | Fit (Icc 0 1) f r} := by
  apply isClosed_iff_forall_filter.mpr
  intro f q hq hs hl
  apply fit_pointwise_limit (F := id) (p := q)
  · exact le_principal_iff.mp hs
  · intro t _
    exact (continuous_apply t).continuousAt.mono_left hl

end Sharp
