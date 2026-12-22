import SharpFrame

/-!
# Recombining scalar fits from the rational planar frame

Each of the 16 edge directions and its quarter-turn has its own scalar
fit. The pairs reconstruct a common affine fit after division by W.
-/

set_option autoImplicit false
noncomputable section
namespace Sharp.Frame

abbrev I := Set.Icc (0 : ℝ) 1

theorem norm_sq (p : Space 2) : ‖p‖^2 = (p 0)^2 + (p 1)^2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, Real.sq_sqrt (by positivity)]

def project (A B : ℝ) : Space 2 →ₗ[ℝ] Space 1 where
  toFun x := Dim.vec (fun _ => A * x 0 + B * x 1)
  map_add' x y := by
    apply PiLp.ext
    intro i
    simp only [Dim.vec_apply, PiLp.add_apply]
    ring
  map_smul' c x := by
    apply PiLp.ext
    intro i
    simp only [Dim.vec_apply, PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
    ring

theorem project_bound {A B : ℝ} (hs : A^2 + B^2 ≤ 98136^2) (x : Space 2) :
    ‖project A B x‖ ≤ 98136 * ‖x‖ := by
  have eq : project A B x = EuclideanSpace.single (0 : Fin 1) (A*x 0+B*x 1) := by
    apply PiLp.ext
    intro i
    rw [EuclideanSpace.single_apply, if_pos (Subsingleton.elim i 0)]
    rfl
  rw [eq, EuclideanSpace.norm_single, Real.norm_eq_abs]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, norm_sq]
  have le := mul_le_mul_of_nonneg_right hs (show 0 ≤ (x 0)^2+(x 1)^2 by positivity)
  nlinarith only [le, sq_nonneg (A*x 1 - B*x 0)]

theorem scalar (f : ℝ → Space 2) {δ : ℝ} (hδ : 0 ≤ δ)
    (hc : ContinuousOn f I) (h : Defect I f δ)
    (A B : ℝ) (hs : A^2 + B^2 ≤ 98136^2) :
    ∃ α β : ℝ, ∀ t ∈ I,
      |A * f t 0 + B * f t 1 - (α + t * β)| ≤ 98136*δ/2 := by
  have hd : Defect I (project A B ∘ f) (98136*δ) := by
    intro x hx y hy z hz hxy hyz
    have hb := (project_bound hs _).trans (mul_le_mul_of_nonneg_left
      (h x hx y hy z hz hxy hyz) (by norm_num : (0:ℝ) ≤ 98136))
    simpa only [map_sub, map_add, map_smul, Function.comp_apply] using hb
  obtain ⟨a,b,hab⟩ := good_half _ _ (by positivity)
    ((project A B).continuous_of_finiteDimensional.comp_continuousOn hc) hd
  refine ⟨a 0, b 0, fun t ht => ?_⟩
  have hl := (PiLp.norm_apply_le ((project A B ∘ f) t - (a + t • b)) (0 : Fin 1)).trans
    (hab t ht)
  rw [Real.norm_eq_abs, show (1/2 : ℝ) * (98136*δ) = 98136*δ/2 by ring] at hl
  exact hl

def SX (α γ : ℕ → ℝ) := ∑ i ∈ Finset.range 16, (a i * α i + b i * γ i)
def SY (α γ : ℕ → ℝ) := ∑ i ∈ Finset.range 16, (-b i * α i + a i * γ i)

theorem combine (X Y t R : ℝ) (α β γ ζ : ℕ → ℝ)
    (h : ∀ i < 16, |a i*X + (-b i)*Y - (α i + t*β i)| ≤ R)
    (j : ∀ i < 16, |b i*X + a i*Y - (γ i + t*ζ i)| ≤ R)
    (x y : ℝ) :
    x * (W*X - (SX α γ + t * SX β ζ)) + y * (W*Y - (SY α γ + t * SY β ζ)) ≤
      (∑ i ∈ Finset.range 16, (|x*a i - y*b i| + |x*b i + y*a i|)) * R := by
  unfold SX SY W
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have p := (le_abs_self ((x*a i-y*b i)*(a i*X + (-b i)*Y - (α i + t*β i))))
  have q := (le_abs_self ((x*b i+y*a i)*(b i*X + a i*Y - (γ i + t*ζ i))))
  rw [abs_mul] at p q
  have p' := p.trans (mul_le_mul_of_nonneg_left (h i (Finset.mem_range.mp hi)) (abs_nonneg _))
  have q' := q.trans (mul_le_mul_of_nonneg_left (j i (Finset.mem_range.mp hi)) (abs_nonneg _))
  linarith only [p', q']

theorem fitFamily (f : ℝ → Space 2) {δ : ℝ} (hδ : 0 ≤ δ)
    (hc : ContinuousOn f I) (h : Defect I f δ) (p q : ℕ → ℝ)
    (hs : ∀ i < 16, (p i)^2 + (q i)^2 ≤ 98136^2) :
    ∃ α β : ℕ → ℝ, ∀ i < 16, ∀ t ∈ I,
      |p i * f t 0 + q i * f t 1 - (α i + t * β i)| ≤ 98136*δ/2 := by
  have he (i : ℕ) : ∃ x y : ℝ, i < 16 → ∀ t ∈ I,
      |p i * f t 0 + q i * f t 1 - (x + t * y)| ≤ 98136*δ/2 := by
    by_cases hi : i < 16
    · obtain ⟨x,y,hxy⟩ := scalar f hδ hc h (p i) (q i) (hs i hi)
      exact ⟨x,y,fun _ => hxy⟩
    · exact ⟨0,0, fun hu => (hi hu).elim⟩
  choose α β hαβ using he
  exact ⟨α,β,hαβ⟩

theorem weight_pos : 0 < W := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 16 * 98134^2) weight

theorem norm_bound {δ : ℝ} (hδ : 0 ≤ δ) (v : Space 2)
    (h : W * ((v 0)^2 + (v 1)^2) ≤
      2*1000000*Real.sqrt ((v 0)^2+(v 1)^2) * (98136*δ/2)) :
    ‖v‖ ≤ 0.636898 * δ := by
  rw [← norm_sq, Real.sqrt_sq (norm_nonneg _)] at h
  rcases (norm_nonneg v).eq_or_lt with hzero|hpos
  · rw [← hzero]
    positivity
  have hb : W * ‖v‖ ≤ (1000000*98136) * δ := by
    apply le_of_mul_le_mul_right _ hpos
    linarith only [h]
  have hr : (1000000*98136) ≤ W * (0.636898 : ℝ) := by linarith only [weight]
  apply le_of_mul_le_mul_left _ weight_pos
  exact hb.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hr hδ)

/-- Convert the polygon support estimate into a bound on the best fit. -/
theorem good_of_support (hsup : ∀ x y : ℝ,
    (∑ i ∈ Finset.range 16, (|x*a i - y*b i| + |x*b i + y*a i|)) ≤
      2*1000000*Real.sqrt (x^2+y^2)) : Good 2 0.636898 := by
  intro f δ hδ hc h
  obtain ⟨α,β,hαβ⟩ := fitFamily f hδ hc h a (fun i => -b i)
    (fun _ hi => by rw [neg_sq]; exact (bounds hi).2.2.2)
  obtain ⟨γ,ζ,hγζ⟩ := fitFamily f hδ hc h b a
    (fun _ hi => by rw [add_comm]; exact (bounds hi).2.2.2)
  let A : Space 2 := !₂[SX α γ / W, SY α γ / W]
  let B : Space 2 := !₂[SX β ζ / W, SY β ζ / W]
  refine ⟨A,B, fun t ht => ?_⟩
  let v := f t - (A + t • B)
  have hx : W * f t 0 - (SX α γ + t * SX β ζ) = W * v 0 := by
    change _ = W * (f t 0 - (SX α γ/W + t*(SX β ζ/W)))
    field_simp [weight_pos.ne']
    ring
  have hy : W * f t 1 - (SY α γ + t * SY β ζ) = W * v 1 := by
    change _ = W * (f t 1 - (SY α γ/W + t*(SY β ζ/W)))
    field_simp [weight_pos.ne']
    ring
  have hb := (combine (f t 0) (f t 1) t (98136*δ/2) α β γ ζ
    (fun i hi => hαβ i hi t ht) (fun i hi => hγζ i hi t ht) (v 0) (v 1)).trans
    (mul_le_mul_of_nonneg_right (hsup (v 0) (v 1)) (by positivity))
  rw [hx,hy] at hb
  apply norm_bound hδ v
  linarith only [hb]

end Sharp.Frame
