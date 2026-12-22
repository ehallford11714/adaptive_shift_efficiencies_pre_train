import WorkAccess

/-!
# Local and global Shannon balances for a label-blind transport step

Use a finite path population X. The origin p, destination r and conserved
label q are functions on that population. The joint law can express a
stochastic channel, including splitting of one origin across destinations.
For information in nats take nonnegative weights with sum one. All KL terms
that enter with positive weight have the required support. An aperture
score is the expected gain over a fixed prior when the posterior is used
at visible sites and the prior is used elsewhere. An observer learning
from the failure to see an item could achieve a different score.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.FlowLog
open Finset Entropy LogLoss Comparison

variable {X A B Y : Type*} [Fintype X] [Fintype A] [Fintype B] [Fintype Y]
    {w : X → ℝ} {p : X → A} {r : X → B} {q : X → Y}

/-- Label blindness on the occupied edges of the transport graph. -/
def Blind (w : X → ℝ) (p : X → A) (r : X → B) (q : X → Y) : Prop :=
  ∀ x, 0 < w x →
    posterior (joint w (fun s => (p s,r s)) q) (p x,r x) = posterior (joint w p q) (p x)

omit [Fintype A] [Fintype B] in
/-- A factorization of the joint table by a common transition kernel suffices.
Empty rows do not need a convention for the transition probabilities. -/
theorem kernel_blind (hw : ∀ x, 0 ≤ w x) (K : A → B → ℝ)
    (hf : ∀ a b y, joint w (fun s => (p s,r s)) q (a,b) y = joint w p q a y * K a b) :
    Blind w p r q := by
  intro x hx
  have hk : K (p x) (r x) ≠ 0 := by
    intro hz
    have hpos : 0 < joint w (fun s => (p s,r s)) q (p x,r x) (q x) :=
      mass_pos hw (fun s => ((p s,r s),q s)) hx
    rw [hf,hz,mul_zero] at hpos
    exact lt_irrefl _ hpos
  funext y
  simp only [posterior,marginal,hf,← sum_mul]
  exact mul_div_mul_right _ _ hk

theorem blind_iff (hw : ∀ x, 0 ≤ w x) :
    Blind w p r q ↔ Ledger.acquired w q p r = 0 :=
  (WorkAccess.no_evidence_iff hw q p r).symm

theorem deterministic_blind (hw : ∀ x, 0 ≤ w x)
    (h : RefinesOnSupport w p r) (q : X → Y) : Blind w p r q :=
  (blind_iff hw).mpr (Ledger.internal_zero hw h q)

omit [Fintype A] in
/-- Nonnegative weights need not sum to one for this identity. -/
theorem site_factor (hw : ∀ x, 0 ≤ w x) (p : X → A) (q : X → Y) (a : A) (y : Y) :
    joint w p q a y = mass w p a * posterior (joint w p q) a y := by
  rw [posterior,marginal_joint]
  rcases (joint_nonneg hw p q a y).eq_or_lt with hz|hs
  · simp [← hz]
  have hm := marginal_pos (joint_nonneg hw p q) a y hs
  rw [marginal_joint] at hm
  exact (mul_div_cancel₀ _ hm.ne').symm

omit [Fintype A] [Fintype B] in
theorem edge_factor (hw : ∀ x, 0 ≤ w x) (h : Blind w p r q) (a : A) (b : B) (y : Y) :
    joint w (fun s => (p s,r s)) q (a,b) y =
      mass w (fun s => (p s,r s)) (a,b) * posterior (joint w p q) a y := by
  rw [site_factor hw]
  rcases (mass_nonneg hw (fun s => (p s,r s)) (a,b)).eq_or_lt with hz|hs
  · rw [← hz,zero_mul,zero_mul]
  obtain ⟨x,hx,he⟩ := occupied hs
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  rw [h x hx]

/-- Integrate a test function over origin, destination and label. -/
theorem edge_integral (hw : ∀ x, 0 ≤ w x) (h : Blind w p r q) (f : A → B → Y → ℝ) :
    (∑ x, w x * f (p x) (r x) (q x)) =
      ∑ a, ∑ b, mass w (fun s => (p s,r s)) (a,b) *
        ∑ y, posterior (joint w p q) a y * f a b y := by
  have hg := sum_grouped w (fun s => ((p s,r s),q s)) (fun t => -f t.1.1 t.1.2 t.2)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at hg
  simp only [neg_mul_neg] at hg
  rw [hg]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  exact congrArg (fun z => z * f a b y) (edge_factor hw h a b y) |>.trans (mul_assoc _ _ _)

/-- KL of two probability rows, used only under a support hypothesis. -/
def divKL (u v : Y → ℝ) : ℝ := ∑ y, u y * Real.log (u y / v y)

theorem row_nonneg {u v : Y → ℝ} (hu : ∀ y, 0 ≤ u y) (hv : ∀ y, 0 ≤ v y)
    (h1 : ∑ y, u y = 1) (h2 : ∑ y, v y = 1) (hs : ∀ y, 0 < u y → 0 < v y) :
    0 ≤ divKL u v := by
  have he := sum_nonneg (s := univ) fun y _ => remainder_nonneg (hu y) (hv y) (hs y)
  rwa [show (∑ y, remainder (u y) (v y)) = divKL u v by
    simp only [remainder,sum_add_distrib,sum_sub_distrib,h1,h2,sub_add_cancel,divKL]] at he

omit [Fintype A] [Fintype B] in
theorem edge_nonneg (hw : ∀ x, 0 ≤ w x) (h : Blind w p r q) (a : A) (b : B)
    (hp : 0 < mass w (fun s => (p s,r s)) (a,b)) :
    0 ≤ divKL (posterior (joint w p q) a) (posterior (joint w r q) b) := by
  obtain ⟨x,hx,he⟩ := occupied hp
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  have hi := valid_posterior (joint_nonneg hw p q)
  have hj := valid_posterior (joint_nonneg hw r q)
  refine row_nonneg (hi.nonneg _) (hj.nonneg _)
    (hi.rows _ (by rw [marginal_joint]; exact mass_pos hw p hx))
    (hj.rows _ (by rw [marginal_joint]; exact mass_pos hw r hx)) ?_
  intro y hy
  have hedge : 0 < joint w (fun s => (p s,r s)) q (p x,r x) y := by
    rw [edge_factor hw h]
    exact mul_pos hp hy
  obtain ⟨t,ht,he⟩ := occupied hedge
  obtain ⟨he,hy'⟩ := Prod.mk.inj he
  have hr : r t = r x := congrArg Prod.snd he
  rw [← hr,← hy']
  exact hj.support _ _ (mass_pos hw (fun u => (r u,q u)) ht)

/-- Weighted information density in a spatial window. -/
def visible (w : X → ℝ) (p : X → A) (q : X → Y) (α : A → ℝ) : ℝ :=
  ∑ x, w x * (α (p x) * Real.log (posterior (joint w p q) (p x) (q x) / mass w q (q x)))

theorem visible_sites (hw : ∀ x, 0 ≤ w x) (p : X → A) (q : X → Y) (α : A → ℝ) :
    visible w p q α =
    ∑ a, mass w p a * (α a * divKL (posterior (joint w p q) a) (mass w q)) := by
  have hg := sum_grouped w (fun s => (p s,q s))
    (fun t => -(α t.1 * Real.log (posterior (joint w p q) t.1 t.2 / mass w q t.2)))
  rw [Fintype.sum_prod_type] at hg
  simp only [neg_mul_neg] at hg
  rw [visible,hg]
  refine sum_congr rfl fun a _ => ?_
  rw [divKL,mul_sum,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  change joint w p q a y * _ = _
  rw [site_factor hw]
  ring

theorem visible_full (hw : ∀ x, 0 ≤ w x) (p : X → A) (q : X → Y) :
    visible w p q (fun _ => 1) = mutualInfo w p q := by
  rw [visible,mutualInfo,H,← conditional_joint,conditional,loss_joint,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rcases (hw x).eq_or_lt with hz|hp
  · simp [← hz]
  have hn := (valid_posterior (joint_nonneg hw p q)).support (p x) (q x)
    (mass_pos hw (fun s => (p s,q s)) hp)
  rw [Real.log_div hn.ne' (mass_pos hw q hp).ne']
  ring

def influx (w : X → ℝ) (p : X → A) (r : X → B) (q : X → Y)
    (α : A → ℝ) (β : B → ℝ) : ℝ :=
  ∑ a, ∑ b, mass w (fun s => (p s,r s)) (a,b) *
    ((β b - α a) * divKL (posterior (joint w p q) a) (mass w q))

def dissipation (w : X → ℝ) (p : X → A) (r : X → B) (q : X → Y)
    (β : B → ℝ) : ℝ :=
  ∑ a, ∑ b, mass w (fun s => (p s,r s)) (a,b) *
    (β b * divKL (posterior (joint w p q) a) (posterior (joint w r q) b))

theorem dissipation_nonneg (hw : ∀ x, 0 ≤ w x) (h : Blind w p r q)
    {β : B → ℝ} (hb : ∀ b, 0 ≤ β b) : 0 ≤ dissipation w p r q β := by
  refine sum_nonneg fun a _ => sum_nonneg fun b _ => ?_
  rcases (mass_nonneg hw (fun s => (p s,r s)) (a,b)).eq_or_lt with hz|hp
  · rw [← hz,zero_mul]
  exact mul_nonneg hp.le (mul_nonneg (hb b) (edge_nonneg hw h a b hp))

/-- The drop due to mixing is weighted by the destination aperture. The
incoming information uses the origin posterior, prior to any mixing. -/
theorem aperture_balance (hw : ∀ x, 0 ≤ w x) (h : Blind w p r q)
    (α : A → ℝ) (β : B → ℝ) :
    visible w r q β - visible w p q α =
      influx w p r q α β - dissipation w p r q β := by
  have hi := edge_integral hw h (fun a b y => (β b - α a) *
    Real.log (posterior (joint w p q) a y / mass w q y))
  have hd := edge_integral hw h (fun a b y => β b *
    Real.log (posterior (joint w p q) a y / posterior (joint w r q) b y))
  have hi' : influx w p r q α β =
      ∑ x, w x * ((β (r x) - α (p x)) *
        Real.log (posterior (joint w p q) (p x) (q x) / mass w q (q x))) := by
    rw [hi]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => congrArg _ ?_
    rw [divKL, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    ring
  have hd' : dissipation w p r q β =
      ∑ x, w x * (β (r x) *
        Real.log (posterior (joint w p q) (p x) (q x) /
          posterior (joint w r q) (r x) (q x))) := by
    rw [hd]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => congrArg _ ?_
    rw [divKL,mul_sum]
    refine sum_congr rfl fun y _ => ?_
    ring
  rw [hi',hd',visible,visible,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rcases (hw x).eq_or_lt with hz|hp
  · simp [← hz]
  have hn := (valid_posterior (joint_nonneg hw p q)).support (p x) (q x)
    (mass_pos hw (fun s => (p s,q s)) hp)
  have hm := (valid_posterior (joint_nonneg hw r q)).support (r x) (q x)
    (mass_pos hw (fun s => (r s,q s)) hp)
  rw [Real.log_div hm.ne' (mass_pos hw q hp).ne',Real.log_div hn.ne' (mass_pos hw q hp).ne',
    Real.log_div hn.ne' hm.ne']
  ring

theorem aperture_gain_iff (hw : ∀ x, 0 ≤ w x) (h : Blind w p r q)
    (α : A → ℝ) (β : B → ℝ) (price : ℝ) :
    visible w p q α + price < visible w r q β ↔
      dissipation w p r q β + price < influx w p r q α β := by
  rw [add_comm,← lt_sub_iff_add_lt,aperture_balance hw h,lt_sub_iff_add_lt,add_comm]

theorem information_drop (hw : ∀ x, 0 ≤ w x) (h : Blind w p r q) :
    mutualInfo w p q - mutualInfo w r q = dissipation w p r q (fun _ => 1) := by
  have he := aperture_balance hw h (fun _ => 1) (fun _ => 1)
  rw [visible_full hw,visible_full hw,
    show influx w p r q (fun _ => 1) (fun _ => 1) = 0 by simp [influx]] at he
  linarith only [he]

theorem data_processing (hw : ∀ x, 0 ≤ w x) (h : Blind w p r q) :
    mutualInfo w r q ≤ mutualInfo w p q := by
  rw [← sub_nonneg,information_drop hw h]
  exact dissipation_nonneg hw h (fun _ => zero_le_one)

theorem preservation_iff (hw : ∀ x, 0 ≤ w x) (h : Blind w p r q) :
    mutualInfo w p q = mutualInfo w r q ↔
      ∀ x, 0 < w x → posterior (joint w p q) (p x) = posterior (joint w r q) (r x) := by
  have hu : Ledger.Update w p r r := fun _ _ _ _ he => congrArg Prod.snd he
  have hn := (blind_iff hw).mp h
  rw [← WorkAccess.preserved_iff hw hu hn]
  have he := Ledger.information_step w p r r q
  constructor <;> intro hi <;> linarith only [hn,hi,he]

theorem strictly_mixing (hw : ∀ x, 0 ≤ w x) (h : Blind w p r q)
    {x y : X} (hx : 0 < w x) (hy : 0 < w y) (hs : r x = r y)
    (hd : posterior (joint w p q) (p x) ≠ posterior (joint w p q) (p y)) :
    mutualInfo w r q < mutualInfo w p q := by
  refine (data_processing hw h).lt_of_ne ?_
  intro he
  have hp := (preservation_iff hw h).mp he.symm
  exact hd (by rw [hp x hx,hp y hy,hs])

theorem decoder_gain_iff (hw : ∀ x, 0 ≤ w x) (h : Blind w p r q)
    {F : Set (A → Y → ℝ)} {G : Set (B → Y → ℝ)}
    (hf : Feasible (joint w p q) F) (hg : Feasible (joint w r q) G) (price : ℝ) :
    risk (joint w r q) G + price < risk (joint w p q) F ↔
      dissipation w p r q (fun _ => 1) + price <
        penalty (joint w p q) F - penalty (joint w r q) G := by
  have he := log_comparison hw hf hg
  rw [information_drop hw h] at he
  constructor <;> intro h₁ <;> linarith only [he,h₁]

section Wind
variable {Z : Type*} [Fintype Z] {z : X → Z}

/-- A wind tag may depend on the origin but supplies no additional label
information given the origin. The route is deterministic given both. -/
theorem tagged_blind (hw : ∀ x, 0 ≤ w x) (hz : Blind w p z q)
    (hr : Ledger.Update w p z r) : Blind w p (fun s => (r s,z s)) q := by
  have href : RefinesOnSupport w (fun s => (p s,z s)) (fun s => (p s,r s,z s)) := by
    intro x y hx hy he
    have hp := Prod.mk.inj he
    exact Prod.ext hp.1 (Prod.ext (hr x y hx hy he) hp.2)
  have he := sub_eq_zero.mp ((blind_iff hw).mp hz)
  apply (blind_iff hw).mpr
  apply le_antisymm _ (Ledger.acquired_nonneg hw _ _ _)
  exact sub_nonpos.mpr (he.le.trans (cond_mono hw href q))

/-- Suppressing the tag preserves label blindness, but may hide information. -/
theorem untagged_blind (hw : ∀ x, 0 ≤ w x)
    (h : Blind w p (fun s => (r s,z s)) q) : Blind w p r q := by
  have href : RefinesOnSupport w (fun s => (p s,r s,z s)) (fun s => (p s,r s)) :=
    fun _ _ _ _ he => by
      have hp := Prod.mk.inj he
      exact Prod.ext hp.1 (Prod.mk.inj hp.2).1
  have he := sub_eq_zero.mp ((blind_iff hw).mp h)
  apply (blind_iff hw).mpr
  apply le_antisymm _ (Ledger.acquired_nonneg hw _ _ _)
  exact sub_nonpos.mpr (he.le.trans (cond_mono hw href q))

/-- Total dissipation separates into mixing that persists even with the
wind tag and loss of track of the tag itself. -/
theorem wind_split (hw : ∀ x, 0 ≤ w x)
    (h : Blind w p (fun s => (r s,z s)) q) :
    dissipation w p r q (fun _ => 1) =
      dissipation w p (fun s => (r s,z s)) q (fun _ => 1) +
      Ledger.acquired w q r z := by
  rw [← information_drop hw (untagged_blind hw h),← information_drop hw h]
  unfold mutualInfo Ledger.acquired
  ring

/-- Each wind realization permits recovery of the origin. Hidden wind can
still dissipate target information through the mixture of those routes. -/
theorem reversible_wind (hw : ∀ x, 0 ≤ w x) (hz : Blind w p z q)
    (route : Ledger.Update w p z r) (back : Ledger.Update w r z p) :
    mutualInfo w p q = mutualInfo w (fun s => (r s,z s)) q ∧
    mutualInfo w p q - mutualInfo w r q = Ledger.acquired w q r z ∧
    0 ≤ Ledger.acquired w q r z ∧ Ledger.acquired w q r z ≤ cond w z r := by
  have he := le_antisymm (show mutualInfo w p q ≤ mutualInfo w (fun s => (r s,z s)) q by
    exact sub_le_sub_left (cond_mono hw back q) _)
    (data_processing hw (tagged_blind hw hz route))
  refine ⟨he,?_,Ledger.acquired_nonneg hw _ _ _, Ledger.acquired_le hw r z q⟩
  rw [he]
  unfold mutualInfo Ledger.acquired
  ring

end Wind
end ShadeInfo.FlowLog
