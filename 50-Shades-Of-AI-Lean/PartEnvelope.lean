import PartCopy
import PartBounds
import PartHausdorff
import PartCeil

/-! The smallest grid-equivalent pseudometric and the exact alphabet criterion. -/
set_option autoImplicit false
noncomputable section
namespace ShadeInfo.GridEnvelope
open Lip PartBounds

universe u
variable {X A : Type u} {Y : Type*} [PseudoMetricSpace A] [PseudoMetricSpace Y]
  [Fintype X] [Nonempty X] {K Δ η L : ℝ} {m k : ℕ}

def values (p : X → A) (K Δ : ℝ) (m : ℕ) (x y : X) : Set ℝ :=
  {v | ∃ b : X → ℕ, (∀ z, b z ≤ m) ∧
      v = |level Δ b x - level Δ b y| - 2 * error p (level Δ b) K}

def env (p : X → A) (K Δ : ℝ) (m : ℕ) (x y : X) : ℝ :=
  sSup (values p K Δ m x y)

theorem zero_mem (p : X → A) (hK : 0 ≤ K) (Δ : ℝ) (m : ℕ) (x y : X) :
    (0:ℝ) ∈ values p K Δ m x y := by
  have e := (error_eq_zero_iff p (level Δ (fun _ => 0)) hK).mpr (by
    intro i j
    simpa [level] using mul_nonneg hK (dist_nonneg (x := p i) (y := p j)))
  exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by rw [e]; simp [level]⟩

theorem env_le (p : X → A) (hK : 0 ≤ K) (Δ : ℝ) (m : ℕ) (x y : X) {v : ℝ}
    (h : ∀ b : X → ℕ, (∀ i, b i ≤ m) →
      |level Δ b x - level Δ b y| - 2 * error p (level Δ b) K ≤ v) :
    env p K Δ m x y ≤ v := by
  apply csSup_le ⟨0,zero_mem p hK Δ m x y⟩
  rintro _ ⟨b,hb,rfl⟩
  exact h b hb

theorem value_le (p : X → A) (hK : 0 ≤ K) (Δ : ℝ) {b : X → ℕ}
    (hb : ∀ i, b i ≤ m) (x y : X) :
    |level Δ b x - level Δ b y| - 2 * error p (level Δ b) K ≤ env p K Δ m x y := by
  refine le_csSup ?_ (show _ ∈ values p K Δ m x y from ⟨b,hb,rfl⟩)
  refine ⟨K * dist (p x) (p y), ?_⟩
  rintro _ ⟨b',_,rfl⟩
  linarith only [pair_le p (level Δ b') hK x y]

theorem nonneg (p : X → A) (hK : 0 ≤ K) (Δ : ℝ) (m : ℕ) (x y : X) :
    0 ≤ env p K Δ m x y := by
  obtain ⟨b,hb,e⟩ := zero_mem p hK Δ m x y
  exact e.le.trans (value_le p hK Δ hb x y)

theorem upper (p : X → A) (hK : 0 ≤ K) (hΔ : 0 < Δ) (m : ℕ) (x y : X) :
    env p K Δ m x y ≤ min (Δ * m) (K * dist (p x) (p y)) := by
  apply env_le p hK
  intro b hb
  have hu : Bounded (Δ * m) (level Δ b) := by
    intro i
    exact ⟨mul_nonneg hΔ.le (Nat.cast_nonneg _),
           mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hb i)) hΔ.le⟩
  linarith only [bounded_pair_le p hK hu x y]

theorem refl (p : X → A) (hK : 0 ≤ K) (hΔ : 0 < Δ) (m : ℕ) (x : X) :
    env p K Δ m x x = 0 := by
  apply le_antisymm _ (nonneg p hK Δ m x x)
  simpa using (upper p hK hΔ m x x).trans (min_le_right _ _)

theorem symm (p : X → A) (hK : 0 ≤ K) (Δ : ℝ) (m : ℕ) (x y : X) :
    env p K Δ m x y = env p K Δ m y x := by
  apply le_antisymm <;> apply env_le p hK <;> intro b hb <;>
    rw [abs_sub_comm] <;> exact value_le p hK Δ hb _ _

theorem copy_bound (p : X → A) (hK : 0 ≤ K) (hΔ : 0 < Δ) (m : ℕ) (x y z : X) :
    env p K Δ m x z ≤ K * dist (p x) (p y) + env p K Δ m y z := by
  classical
  by_cases h : z = y
  · subst z
    rw [refl p hK hΔ,add_zero]
    exact (upper p hK hΔ m x y).trans (min_le_right _ _)
  apply env_le p hK
  intro b hb
  have hb' : ∀ i, Function.update b y (b x) i ≤ m := by
    intro i
    by_cases hi : i = y
    · subst i; simpa using hb x
    · simpa [hi] using hb i
  have hr := value_le p hK Δ hb' y z
  have he := copy_error_le p b x y Δ hK
  simp only [level, Function.update_self, Function.update_of_ne h] at hr he ⊢
  linarith only [hr,he]

theorem lower (p : X → A) (hK : 0 ≤ K) (hΔ : 0 < Δ) (hm : 2 ≤ m) (x z : X) :
    min (K * dist (p x) (p z)) (Δ * ((m : ℝ)-1)) ≤ env p K Δ m x z := by
  by_cases hx : x = z
  · subst x
    exact (min_le_left _ _).trans (by simp [refl p hK hΔ])
  obtain ⟨b,hb,hx',hz,he⟩ := PartExact.ceil_witness p hK hΔ hm x z hx
  have hl := value_le p hK Δ hb x z
  have hn : 0 ≤ Δ * (m:ℝ) := mul_nonneg hΔ.le (Nat.cast_nonneg _)
  simp only [level,hx',hz,Nat.cast_zero,mul_zero,sub_zero,abs_of_nonneg hn] at hl he
  linarith only [hl,he]

theorem triangle (p : X → A) (hK : 0 ≤ K) (hΔ : 0 < Δ) (hm : 2 ≤ m) (x y z : X) :
    env p K Δ m x z ≤ env p K Δ m x y + env p K Δ m y z := by
  rcases le_total (K * dist (p x) (p y)) (env p K Δ m x y) with h|h
  · exact (copy_bound p hK hΔ m x y z).trans (add_le_add_right h _)
  by_cases hy : K * dist (p y) (p z) ≤ env p K Δ m y z
  · have hx := copy_bound p hK hΔ m z y x
    rw [symm p hK Δ m z x,dist_comm,symm p hK Δ m y x] at hx
    linarith only [hx,hy]
  by_cases hx : K * dist (p x) (p y) ≤ env p K Δ m x y
  · linarith only [hx,copy_bound p hK hΔ m x y z]
  have h₁ := (min_le_iff.mp (lower p hK hΔ hm x y)).resolve_left hx
  have h₂ := (min_le_iff.mp (lower p hK hΔ hm y z)).resolve_left hy
  have hh := mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ m by exact_mod_cast hm) hΔ.le
  linarith only [h₁,h₂,hh,(upper p hK hΔ m x z).trans (min_le_left _ _)]


theorem binary (p : X → A) (hK : 0 ≤ K) (Δ : ℝ) (x y : X) :
    env p K Δ 1 x y = singleLink p K Δ x y := by
  classical
  have h := binary_reconstruct p K Δ x y
  apply le_antisymm
  · apply env_le p hK
    intro b hb
    apply h.2
    refine ⟨level Δ b, ?_,rfl⟩
    intro i
    have hi := hb i
    rcases (show b i = 0 ∨ b i = 1 by omega) with hi|hi <;> simp [level,hi]
  · obtain ⟨q,hq,hv⟩ := h.1
    let b : X → ℕ := fun i => if q i = 0 then 0 else 1
    have hb : ∀ i, b i ≤ 1 := by intro i; unfold b; split <;> decide
    have he : level Δ b = q := by
      funext i
      rcases hq i with hi|hi
      · simp [level,b,hi]
      · by_cases h0 : q i = 0
        · simp [level,b,h0]
        · simp [level,b,h0,← hi]
    have hl := value_le p hK Δ hb x y
    change |q x - q y| - 2 * error p q K = singleLink p K Δ x y at hv
    rw [he,hv] at hl
    exact hl

theorem triangle_all (p : X → A) (hK : 0 ≤ K) (hΔ : 0 < Δ) (hm : 1 ≤ m) (x y z : X) :
    env p K Δ m x z ≤ env p K Δ m x y + env p K Δ m y z := by
  rcases eq_or_lt_of_le hm with h|h
  · subst m
    simp only [binary p hK]
    apply (singleLink_strong_triangle p hK hΔ.le x y z).trans
    exact max_le (le_add_of_nonneg_right (singleLink_nonneg p hK _ y z))
      (le_add_of_nonneg_left (singleLink_nonneg p hK _ x y))
  · exact triangle p hK hΔ h x y z

theorem row_distance (p : X → A) (hK : 0 ≤ K) (hΔ : 0 < Δ) (hm : 1 ≤ m) (x y : X) :
    dist (env p K Δ m x) (env p K Δ m y) = env p K Δ m x y := by
  apply le_antisymm
  · apply (dist_pi_le_iff (nonneg p hK Δ m x y)).mpr
    intro z
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith only [triangle_all p hK hΔ hm x y z,
      triangle_all p hK hΔ hm y x z,symm p hK Δ m y x]
  · have hh := dist_le_pi_dist (env p K Δ m x) (env p K Δ m y) y
    rw [Real.dist_eq,refl p hK hΔ,sub_zero,abs_of_nonneg (nonneg p hK Δ m x y)] at hh
    exact hh

theorem same_grid (p : X → A) (hK : 0 ≤ K) (hΔ : 0 < Δ) (hm : 1 ≤ m)
    (b : X → ℕ) (hb : ∀ i, b i ≤ m) :
    error (env p K Δ m) (level Δ b) 1 = error p (level Δ b) K := by
  have ho : (0:ℝ) ≤ 1 := zero_le_one
  apply le_antisymm
  · rw [error_le_iff _ _ ho, fits_iff _ _ ho]
    intro x y
    rw [one_mul,row_distance p hK hΔ hm]
    linarith only [value_le p hK Δ hb x y]
  · rw [error_le_iff _ _ hK, fits_iff _ _ hK]
    intro x y
    have h := pair_le (env p K Δ m) (level Δ b) ho x y
    rw [one_mul,row_distance p hK hΔ hm] at h
    linarith only [h, (upper p hK hΔ m x y).trans (min_le_right _ _)]

theorem minimal (p : X → A) (r : X → Y) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (he : Accurate p r K L Δ m η) (x y : X) :
    env p K Δ m x y ≤ L * dist (r x) (r y) + 2 * η := by
  apply env_le p hK
  intro b hb
  linarith only [(abs_le.mp (he b hb)).1,pair_le r (level Δ b) hL x y]

theorem partition_iff (p : X → A) (hK : 0 ≤ K) (hΔ : 0 < Δ) (hm : 1 ≤ m)
    (c : X → Fin k) :
    (∃ g : Fin k → X → ℝ, Accurate p (g ∘ c) K 1 Δ m η) ↔
    Proper (env p K Δ m) (2*η) c := by
  constructor
  · rintro ⟨g,he⟩ x y hxy hc
    have h := minimal p (g ∘ c) hK zero_le_one he x y
    simp [Function.comp_apply,hc] at h
    exact not_le.mpr hxy h
  · intro hc
    have hd : ∀ x y, c x = c y → 1 * dist (env p K Δ m x) (env p K Δ m y) ≤ 2 * η := by
      intro x y he
      rw [one_mul,row_distance p hK hΔ hm]
      exact le_of_not_gt (fun ht => hc x y ht he)
    obtain ⟨g,hg⟩ := (Hausdorff.unrestricted_iff c (env p K Δ m) zero_le_one).mpr hd
    refine ⟨g,?_⟩
    intro b hb
    rw [← same_grid p hK hΔ hm b hb]
    exact hg _

theorem admits_iff (p : X → A) (hK : 0 ≤ K) (hΔ : 0 < Δ) (hm : 1 ≤ m) (k : ℕ) :
    Admits p K Δ m η k ↔ ∃ c : X → Fin k, Proper (env p K Δ m) (2*η) c := by
  constructor
  · rintro ⟨Y,inst,r,L,c,hL,he,hc⟩
    refine ⟨c,?_⟩
    intro x y hxy hy
    have h := minimal p r hK hL he x y
    rw [hc x y hy,dist_self,mul_zero,zero_add] at h
    exact not_le.mpr hxy h
  · rintro ⟨c,hc⟩
    obtain ⟨g,hg⟩ := (partition_iff p hK hΔ hm c).mpr hc
    exact ⟨X → ℝ,inferInstance,g ∘ c,1,c,zero_le_one,hg,fun _ _ he => congrArg g he⟩

theorem alphabet_eq (p : X → A) (hK : 0 ≤ K) (hΔ : 0 < Δ) (hm : 1 ≤ m) (η : ℝ) :
    alphabet p K Δ m η = chromatic (env p K Δ m) (2*η) := by
  unfold alphabet chromatic
  congr 1
  ext k
  exact admits_iff p hK hΔ hm k

theorem fine_regime (p : X → A) (hK : 0 ≤ K) (hΔ : 0 < Δ) (hm : 2 ≤ m)
    (hη : 2 * η < Δ * ((m:ℝ)-1)) :
    alphabet p K Δ m η = chromatic (clipped p K Δ m) (2*η) := by
  rw [alphabet_eq p hK hΔ (by omega : 1 ≤ m)]
  unfold chromatic
  congr 1
  ext k
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c,fun x y h => hc x y ?_⟩
    exact lt_of_lt_of_le (lt_min (lt_of_lt_of_le h (min_le_right _ _)) hη)
      (lower p hK hΔ hm x y)
  · rintro ⟨c,hc⟩
    exact ⟨c,fun x y h => hc x y (lt_of_lt_of_le h (upper p hK hΔ m x y))⟩


/-- Exact isometry between the grid error profiles and half the uniform
distance of their corresponding envelopes. -/
theorem isometry {Z : Type u} [PseudoMetricSpace Z] (p : X → A) (r : X → Z)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hΔ : 0 < Δ) (hm : 1 ≤ m) :
    Accurate p r K L Δ m η ↔
      ∀ i j, |env p K Δ m i j - env r L Δ m i j| ≤ 2 * η := by
  constructor
  · intro h i j
    apply abs_le.mpr
    have hr : Accurate r p L K Δ m η := by
      intro b hb
      rw [abs_sub_comm]
      exact h b hb
    have he : Accurate p (env r L Δ m) K 1 Δ m η := by
      intro b hb
      rw [same_grid r hL hΔ hm b hb]
      exact h b hb
    have hf : Accurate r (env p K Δ m) L 1 Δ m η := by
      intro b hb
      rw [same_grid p hK hΔ hm b hb]
      exact hr b hb
    have e := minimal p _ hK zero_le_one he i j
    have f := minimal r _ hL zero_le_one hf i j
    rw [one_mul,row_distance r hL hΔ hm] at e
    rw [one_mul,row_distance p hK hΔ hm] at f
    constructor <;> linarith only [e,f]
  · intro h b hb
    rw [← same_grid p hK hΔ hm b hb, ← same_grid r hL hΔ hm b hb]
    apply (profile_abs_iff _ _ zero_le_one zero_le_one).mpr _ _
    intro i j
    simpa only [one_mul,row_distance p hK hΔ hm,row_distance r hL hΔ hm] using h i j
end ShadeInfo.GridEnvelope
