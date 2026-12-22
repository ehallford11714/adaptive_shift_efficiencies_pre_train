import DynPrice

/-!
# Exchange between a readable and an unread compartment

A fair sign is carried by every packet. Transport and the event of being
readable are independent of this sign. The reader either sees the sign
perfectly or receives a single erasure symbol. Thus the covered fraction is
the reduction of optimal squared loss below its blind value of one.
At each tick a fraction a of the unread packet mass enters the reader and
a fraction b of the readable mass leaves. Both fluxes use the old masses.
This model moves packets without blending their labels or acquiring evidence.
Work w is constant per tick. A price c is a loss charge for a whole tick.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.Exchange
open Filter

/-- Predictions on negative, positive, and erased packets, respectively. -/
def erasureLoss (q m p d : ℝ) : ℝ :=
  q/2*((m+1)^2 + (p-1)^2) + (1-q)/2*((d+1)^2 + (d-1)^2)

theorem erasure_optimum {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) :
    IsLeast {l | ∃ m p d, erasureLoss q m p d = l} (1-q) := by
  constructor
  · exact ⟨-1,1,0,by unfold erasureLoss; ring⟩
  · rintro l ⟨m,p,d,rfl⟩
    unfold erasureLoss
    have h₁ : 0 ≤ q/2*((m+1)^2 + (p-1)^2) := by positivity
    have h₂ := mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg d)
    linarith only [h₁,h₂]

def step (a b q : ℝ) : ℝ := a*(1-q) + (1-b)*q

theorem affine (a b q : ℝ) : step a b q = a + (1-a-b)*q := by
  unfold step; ring

theorem probability {a b q : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    step a b q ∈ Set.Icc (0:ℝ) 1 := by
  unfold step
  constructor
  · exact add_nonneg (mul_nonneg ha.1 (sub_nonneg.mpr hq.2))
      (mul_nonneg (sub_nonneg.mpr hb.2) hq.1)
  · have h₁ := mul_le_mul_of_nonneg_right ha.2 (sub_nonneg.mpr hq.2)
    have h₂ := mul_nonneg hb.1 hq.1
    linarith only [h₁,h₂]

def access (r a b : ℝ) : ℕ → ℝ
  | 0 => r
  | n+1 => step a b (access r a b n)

theorem access_probability {r a b : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    access r a b n ∈ Set.Icc (0:ℝ) 1 := by
  induction n with
  | zero => exact hr
  | succ n ih => exact probability ha hb ih

theorem no_leak (r a : ℝ) (n : ℕ) :
    access r a 0 n = 1-(1-r)*(1-a)^n := by
  induction n with
  | zero => simp [access]
  | succ n ih => rw [access,ih,pow_succ,affine]; ring

theorem difference (r s a b : ℝ) (n : ℕ) :
    access r a b n - access s a b n = (r-s)*(1-a-b)^n := by
  induction n with
  | zero => simp [access]
  | succ n ih =>
    rw [access,access,affine,affine,pow_succ,← mul_assoc (r-s),← ih]
    ring

theorem equilibrium_iff {a b : ℝ} (h : 0 < a+b) (q : ℝ) :
    step a b q = q ↔ q = a/(a+b) := by
  rw [affine,eq_div_iff h.ne']
  constructor <;> intro he <;> linarith only [he]

theorem closed_form (r : ℝ) {a b : ℝ} (h : 0 < a+b) (n : ℕ) :
    access r a b n = (r-a/(a+b))*(1-a-b)^n + a/(a+b) := by
  have fix (k : ℕ) : access (a/(a+b)) a b k = a/(a+b) := by
    induction k with
    | zero => rfl
    | succ j hj => rw [access,hj,(equilibrium_iff h _).mpr rfl]
  have hd := difference r (a/(a+b)) a b n
  rw [fix] at hd
  exact sub_eq_iff_eq_add.mp hd

/-- Beyond the monotonic regime, convergence still holds for a+b < 2. -/
theorem stable (r : ℝ) {a b : ℝ} (h : 0 < a+b) (hu : a+b < 2) :
    Tendsto (access r a b) atTop (nhds (a/(a+b))) := by
  have hp : |1-a-b| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
  have ht := ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hp).const_mul
    (r-a/(a+b))).add_const (a/(a+b))
  rw [show access r a b = _ from funext (closed_form r h)]
  simpa using ht

theorem exchange_cycle (r : ℝ) (n : ℕ) :
    access r 1 1 (n+2) = access r 1 1 n ∧
    access r 1 1 (n+1) = 1-access r 1 1 n := by
  rw [access,access,affine,affine]
  constructor <;> ring

/-- One-step improvement in the optimal erasure loss. -/
def gain (r a b : ℝ) (n : ℕ) : ℝ := (a*(1-r)-b*r)*(1-a-b)^n

theorem gain_eq (r a b : ℝ) (n : ℕ) :
    access r a b (n+1) - access r a b n = gain r a b n := by
  induction n with
  | zero => simp [access,affine,gain]; ring
  | succ n ih =>
    have h : gain r a b (n+1) = gain r a b n * (1-a-b) := by
      rw [gain,gain,pow_succ,mul_assoc]
    rw [h]
    change step a b (access r a b (n+1)) - step a b (access r a b n) = _
    rw [affine,affine,← ih]
    ring

variable {r a b w c : ℝ}

/-- The positive-gain, nonoscillating regime. -/
theorem gain_antitone (h : 0 ≤ a+b) (hu : a+b ≤ 1) (hg : b*r ≤ a*(1-r)) :
    Antitone (gain r a b) := by
  intro n m hnm
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by linarith) (by linarith) hnm) (sub_nonneg.mpr hg)

theorem access_monotone (hu : a+b ≤ 1) (hg : b*r ≤ a*(1-r)) :
    Monotone (access r a b) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [← sub_nonneg, gain_eq]
  exact mul_nonneg (sub_nonneg.mpr hg) (pow_nonneg (by linarith) _)

/-- Horizon n has n constant-work ticks. Ratios below are compared only at n>0. -/
def efficiency (r a b w : ℝ) (n : ℕ) : ℝ := (access r a b n-r)/(n*w)

theorem marginal_le_average (hm : Antitone (gain r a b)) (n : ℕ) :
    n * gain r a b n ≤ access r a b n - r := by
  induction n with
  | zero => simp [access]
  | succ n ih =>
    have hs := hm (Nat.le_succ n)
    have he := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) n)
    rw [Nat.cast_succ]
    linarith only [ih,he,hs,gain_eq r a b n]

theorem efficiency_step (hm : Antitone (gain r a b)) (hw : 0 < w)
    {n : ℕ} (hn : 0 < n) :
    efficiency r a b w (n+1) ≤ efficiency r a b w n := by
  unfold efficiency
  rw [div_le_div_iff₀ (by positivity) (by positivity),Nat.cast_succ,
    ← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hw.le
  have he : (n:ℝ) * (access r a b (n+1) - access r a b n) = (n:ℝ) * gain r a b n := by
    rw [gain_eq]
  linarith only [marginal_le_average hm n,he]

theorem efficiency_antitone (hm : Antitone (gain r a b)) (hw : 0 < w)
    {n k : ℕ} (hn : 0 < n) (hk : n ≤ k) :
    efficiency r a b w k ≤ efficiency r a b w n := by
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => exact (efficiency_step hm hw (hn.trans_le hj)).trans ih

def priced (r a b c : ℝ) (n : ℕ) : ℝ := 1-access r a b n+n*c

theorem price_step (r a b c : ℝ) (n : ℕ) :
    priced r a b c (n+1) - priced r a b c n = c - gain r a b n := by
  unfold priced
  rw [Nat.cast_succ]
  linarith only [gain_eq r a b n]

theorem stop_iff (hm : Antitone (gain r a b)) (n : ℕ) :
    (∀ k, n ≤ k → priced r a b c n ≤ priced r a b c k) ↔ gain r a b n ≤ c := by
  constructor
  · intro h
    linarith only [h (n+1) (Nat.le_succ n),price_step r a b c n]
  · intro h k hk
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      linarith only [ih,(hm hj).trans h,price_step r a b c j]

theorem best_horizon (hm : Antitone (gain r a b)) (n : ℕ)
    (hc : gain r a b n ≤ c) (he : ∀ j, j < n → c ≤ gain r a b j) :
    IsLeast (Set.range (priced r a b c)) (priced r a b c n) := by
  refine ⟨Set.mem_range_self n,?_⟩
  rintro y ⟨k,rfl⟩
  rcases le_total n k with h|h
  · exact (stop_iff hm n).mpr hc k h
  · have aux (j : ℕ) (hj : k ≤ j) (hj' : j ≤ n) :
        priced r a b c j ≤ priced r a b c k := by
      induction j, hj using Nat.le_induction with
      | base => exact le_rfl
      | succ i hi ih =>
        linarith only [he i hj',ih (Nat.le_of_succ_le hj'),price_step r a b c i]
    exact aux n h le_rfl

/-- A positive price ensures the threshold is reached in finite time. -/
theorem first_threshold (h : 0 < a+b) (hu : a+b ≤ 1) (hg : b*r ≤ a*(1-r))
    (hc : 0 < c) :
    ∃ n, gain r a b n ≤ c ∧ (∀ j < n, c < gain r a b j) ∧
      IsLeast (Set.range (priced r a b c)) (priced r a b c n) := by
  have ht : Tendsto (gain r a b) atTop (nhds 0) := by
    have ht' := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1-a-b by linarith) (by linarith)).const_mul (a*(1-r)-b*r)
    simpa [gain] using ht'
  have hce : ∃ n, gain r a b n ≤ c := by
    obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hc)).exists
    exact ⟨n,le_of_lt hn⟩
  have hj : ∀ j < Nat.find hce, c < gain r a b j :=
    fun _ hlt => lt_of_not_ge (Nat.find_min hce hlt)
  exact ⟨_,Nat.find_spec hce,hj,best_horizon (gain_antitone h.le hu hg) _
    (Nat.find_spec hce) (fun j hj' => (hj j hj').le)⟩

/-- A perturbation of the crossing rates costs at most epsilon per tick,
since the two affected fractions are complementary. -/
theorem rate_shift {u v q ε : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hu : |u-a| ≤ ε) (hv : |v-b| ≤ ε) :
    |step u v q - step a b q| ≤ ε := by
  have h₁ := mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hq.2)
  have h₂ := mul_le_mul_of_nonneg_right hv hq.1
  rw [show step u v q - step a b q = (u-a)*(1-q) - (v-b)*q by unfold step; ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hq.2),abs_of_nonneg hq.1]
  linarith only [h₁,h₂]

/-- Time-dependent forcing may change both exchange rates at each tick.
The comparison is with the unperturbed system and uses the same initial state.
The geometric bound applies in both monotone and oscillating regimes. -/
theorem forced_bound {u v y : ℕ → ℝ} {ε : ℝ}
    (h : 0 < a+b) (hu : a+b < 2)
    (hr : r ∈ Set.Icc (0:ℝ) 1) (h₀ : y 0 = r)
    (hy : ∀ i, y (i+1) = step (u i) (v i) (y i))
    (he : ∀ i, u i ∈ Set.Icc (0:ℝ) 1 ∧ v i ∈ Set.Icc (0:ℝ) 1)
    (hf : ∀ i, |u i-a| ≤ ε ∧ |v i-b| ≤ ε) (n : ℕ) :
    |y n-access r a b n| ≤ ε * (1-|1-a-b|^n) / (1-|1-a-b|) := by
  have hl : |1-a-b| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
  have hp (i : ℕ) : y i ∈ Set.Icc (0:ℝ) 1 := by
    induction i with
    | zero => rwa [h₀]
    | succ j hj => rw [hy]; exact probability (he j).1 (he j).2 hj
  induction n with
  | zero => simp [access,h₀]
  | succ n ih =>
    rw [hy,access]
    apply (abs_sub_le _ (step a b (y n)) _).trans
    have h₁ := rate_shift (hp n) (hf n).1 (hf n).2
    rw [show step a b (y n) - step a b (access r a b n) =
          (1-a-b)*(y n-access r a b n) by rw [affine,affine]; ring, abs_mul]
    refine (add_le_add h₁ (mul_le_mul_of_nonneg_left ih (abs_nonneg _))).trans ?_
    apply le_of_eq
    have hn : 1-|1-a-b| ≠ 0 := (sub_pos.mpr hl).ne'
    rw [pow_succ]
    field_simp
    ring

end ShadeInfo.Exchange
