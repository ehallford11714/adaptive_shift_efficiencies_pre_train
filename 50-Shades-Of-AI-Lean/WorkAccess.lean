import DynLedger

/-!
# Access to a target under computation, recoding and observation

Absence of new target information only requires equality of the two
posteriors on support. Independent seeds are permitted. A decoder family
is compared on its own alphabet, and transport is a separate hypothesis.
For a complete transcript the slack below the priced fitted-loss ceiling
is exactly the loss of evidence plus the final decoder divergence.
-/

set_option autoImplicit false
noncomputable section
namespace ShadeInfo.WorkAccess
open Finset Entropy LogLoss Ledger

variable {X A B Z Y : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype Z]
    {w : X → ℝ} {p : X → A} {r : X → B} {q : X → Y} {z : X → Z}
    {F : Set (A → Y → ℝ)} {G : Set (B → Y → ℝ)}
    {g : A → Y → ℝ} {h : B → Y → ℝ}

/-- An observation may be random given the old reading. It need only leave
the conditional target law unchanged. -/
theorem no_evidence_iff (hw : ∀ x, 0 ≤ w x) (q : X → Y) (p : X → A) (z : X → Z) :
    acquired w q p z = 0 ↔ ∀ x, 0 < w x →
      posterior (joint w (fun s => (p s,z s)) q) (p x,z x) =
        posterior (joint w p q) (p x) := by
  rw [acquired,sub_eq_zero,eq_comm]
  exact cond_eq_iff hw (fun _ _ _ _ he => congrArg Prod.fst he) q

theorem preserved_iff (hw : ∀ x, 0 ≤ w x) (hu : Update w p z r)
    (hn : acquired w q p z = 0) :
    discarded w q p z r = 0 ↔ ∀ x, 0 < w x →
      posterior (joint w p q) (p x) = posterior (joint w r q) (r x) := by
  have he := (no_evidence_iff hw q p z).mp hn
  rw [no_discard_iff hw hu q]
  exact ⟨fun h₁ x hx => (he x hx).symm.trans (h₁ x hx),
    fun h₁ x hx => (he x hx).trans (h₁ x hx)⟩

/-- The gain criterion permits statistically uninformative extra inputs,
even when the new reading is not a function of the old reading alone. -/
theorem gain_iff (hw : ∀ x, 0 ≤ w x) (hu : Update w p z r)
    (hn : acquired w q p z = 0)
    (hf : Feasible (joint w p q) F) (hg : Feasible (joint w r q) G) (c : ℝ) :
    0 ≤ discarded w q p z r ∧
    (risk (joint w r q) G + c < risk (joint w p q) F ↔
      discarded w q p z r + c < penalty (joint w p q) F - penalty (joint w r q) G) := by
  have he := step_balance hw hf hg z
  rw [hn] at he
  exact ⟨discarded_nonneg hw hu q, by constructor <;> intro h₁ <;> linarith only [h₁,he]⟩

theorem pure_access_iff (hw : ∀ x, 0 ≤ w x) (hu : Update w p z r)
    (hn : acquired w q p z = 0)
    (hf : Feasible (joint w p q) F) (hg : Feasible (joint w r q) G) :
    risk (joint w p q) F - risk (joint w r q) G =
      penalty (joint w p q) F - penalty (joint w r q) G ↔
    ∀ x, 0 < w x → posterior (joint w p q) (p x) = posterior (joint w r q) (r x) := by
  rw [← preserved_iff hw hu hn, step_balance hw hf hg z, hn]
  constructor <;> intro he <;> linarith

omit [Fintype Z] in
/-- The output is scored on r, but its optimum is assessed against p.
Pulling the decoder back to p gives the exact equality case. -/
theorem reproduces_iff (hw : ∀ x, 0 ≤ w x) (href : RefinesOnSupport w p r)
    (hv : Valid (joint w r q) h) :
    loss (joint w r q) h = cond w q p ↔
      ∀ x, 0 < w x → h (r x) = posterior (joint w p q) (p x) := by
  rw [← loss_lift hw (pull_apply href h) q, ← conditional_joint,
    bayes_eq_iff (joint_nonneg hw p q) (valid_pull hw href hv)]
  constructor
  · intro he x hx
    have hs := funext (he (p x) (by rw [marginal_joint]; exact mass_pos hw p hx))
    rw [pull_apply href h x hx] at hs
    exact hs
  · intro he a ha y
    rw [marginal_joint] at ha
    obtain ⟨x,hx,rfl⟩ := occupied ha
    rw [pull_apply href h x hx,he x hx]

/-- A predictor that already has the posterior cannot benefit from
computation without new target information. The output need not optimize
over any decoder class. Equality characterizes its behavior on support. -/
theorem posterior_saturated (hw : ∀ x, 0 ≤ w x) (hu : Update w p z r)
    (hn : acquired w q p z = 0) (hv : Valid (joint w r q) h) :
    loss (joint w p q) (posterior (joint w p q)) ≤ loss (joint w r q) h ∧
    (loss (joint w r q) h = loss (joint w p q) (posterior (joint w p q)) ↔
      ∀ x, 0 < w x → h (r x) = posterior (joint w p q) (p x)) := by
  have hp := (no_evidence_iff hw q p z).mp hn
  have hc := sub_eq_zero.mp hn
  rw [← conditional, conditional_joint, hc]
  constructor
  · have he := bayes_bound (joint_nonneg hw r q) hv
    rw [conditional_joint] at he
    exact (cond_mono hw hu q).trans he
  · rw [reproduces_iff hw hu hv]
    exact ⟨fun h₁ x hx => (h₁ x hx).trans (hp x hx),
      fun h₁ x hx => (h₁ x hx).trans (hp x hx).symm⟩

/-- Attainment by the initial family suffices for the optimal-risk version. -/
theorem saturated_family (hw : ∀ x, 0 ≤ w x) (hu : Update w p z r)
    (hn : acquired w q p z = 0) (hf : posterior (joint w p q) ∈ F)
    (hg : Feasible (joint w r q) G) :
    risk (joint w p q) F ≤ risk (joint w r q) G := by
  rw [posterior_optimal (joint_nonneg hw p q) hf]
  exact le_risk hg (fun _ _ hv => (posterior_saturated hw hu hn hv).1)

section Transport
omit [Fintype Z]

/-- Simulation via precomposition only needs agreement on occupied inputs.
It transfers existence of supported predictors as well as the risk order. -/
theorem transport (hw : ∀ x, 0 ≤ w x) (hf : Feasible (joint w p q) F)
    (k : B → A) (hk : ∀ x, 0 < w x → k (r x) = p x)
    (hc : ∀ u ∈ F, (fun b => u (k b)) ∈ G) :
    Feasible (joint w r q) G ∧ risk (joint w r q) G ≤ risk (joint w p q) F := by
  have he (u : A → Y → ℝ) (x : X) (hx : 0 < w x) : u (k (r x)) = u (p x) :=
    congrArg u (hk x hx)
  constructor
  · obtain ⟨u,hu,hv⟩ := hf
    exact ⟨_,hc u hu,valid_lift hw hv (fun b y => hv.nonneg (k b) y) (he u)⟩
  · apply risk_lift hw hf
    intro u hu hv
    exact ⟨_,hc u hu,fun b y => hv.nonneg (k b) y,he u⟩

/-- A reversible encoding must also transport the prediction families to
guarantee access invariance. Neither optimum need be attained. -/
theorem reversible (hw : ∀ x, 0 ≤ w x) (hf : Feasible (joint w p q) F)
    (f : A → B) (k : B → A)
    (hfwd : ∀ x, 0 < w x → f (p x) = r x) (hbwd : ∀ x, 0 < w x → k (r x) = p x)
    (hF : ∀ u ∈ F, (fun b => u (k b)) ∈ G) (hG : ∀ v ∈ G, (fun a => v (f a)) ∈ F) :
    Feasible (joint w r q) G ∧
    risk (joint w p q) F = risk (joint w r q) G ∧
    penalty (joint w p q) F = penalty (joint w r q) G ∧
    ∀ (u : A → Y → ℝ) (v : B → Y → ℝ),
      loss (joint w p q) u - loss (joint w r q) v =
        excess (joint w p q) F u - excess (joint w r q) G v := by
  obtain ⟨hg,he⟩ := transport hw hf k hbwd hF
  have hr := le_antisymm (transport hw hg f hfwd hG).2 he
  have hp : RefinesOnSupport w p r := fun x y hx hy hxy =>
    (hfwd x hx).symm.trans ((congrArg f hxy).trans (hfwd y hy))
  have hs : RefinesOnSupport w r p := fun x y hx hy hxy =>
    (hbwd x hx).symm.trans ((congrArg k hxy).trans (hbwd y hy))
  have hc := le_antisymm (cond_mono hw hp q) (cond_mono hw hs q)
  refine ⟨hg,hr,?_,?_⟩
  · rw [joint_decomposition hw hf,joint_decomposition hw hg,hc] at hr
    exact add_left_cancel hr
  · intro u v
    unfold excess
    rw [hr]
    ring

/-- Approximate transport can be checked on the realized answers. A bound
on the pointwise log-score deficit transfers to an integrated risk bound. -/
theorem approximate_transport (hw : ∀ x, 0 ≤ w x) (hf : Feasible (joint w p q) F)
    (ε : X → ℝ)
    (ht : ∀ u ∈ F, Valid (joint w p q) u →
      ∃ v ∈ G, Valid (joint w r q) v ∧ ∀ x, 0 < w x →
        Real.log (u (p x) (q x)) ≤ Real.log (v (r x) (q x)) + ε x) :
    risk (joint w r q) G ≤ risk (joint w p q) F + ∑ x, w x * ε x := by
  rw [← sub_le_iff_le_add]
  refine le_risk hf fun u hu hv => ?_
  obtain ⟨v,hvG,hvv,he⟩ := ht u hu hv
  rw [sub_le_iff_le_add]
  refine (risk_le (joint_nonneg hw r q) hvv hvG).trans ?_
  rw [loss_joint,loss_joint,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rcases (hw x).eq_or_lt with hz|hp
  · simp [← hz]
  · have hm := mul_le_mul_of_nonneg_left (he x hp) hp.le
    linarith only [hm]

end Transport

section Priced
omit [Fintype A] [Fintype B]
variable {U V : ℕ → Type*} [∀ i, Fintype (U i)] {n : ℕ}
    (P : (t : ℕ) → X → U t) (O : (t : ℕ) → X → V t)
    {D : Set (U 0 → Y → ℝ)} {d : U 0 → Y → ℝ} {e : U n → Y → ℝ}

/-- The certificate uses a single complete transcript, including any
informative branches. The final decoder can be arbitrary and supported.
The price is subtracted once from the gross ceiling. -/
theorem fitted_ceiling (hw : ∀ x, 0 ≤ w x)
    (hd : d ∈ D) (hdv : Valid (joint w (P 0) q) d)
    (hev : Valid (joint w (P n) q) e) (T : X → Z)
    (hu : ∀ t < n, Update w (P t) (O t) (P (t+1)))
    (ht : ∀ t < n, Update w (P 0) T (O t)) (price : ℕ → ℝ) :
    let net := loss (joint w (P 0) q) d - loss (joint w (P n) q) e - ∑ t ∈ range n, price t
    let cap := penalty (joint w (P 0) q) D + excess (joint w (P 0) q) D d +
      acquired w q (P 0) T - ∑ t ∈ range n, price t
    cap - net = discarded w q (P 0) T (P n) + weightedKL (joint w (P n) q) e ∧
    net ≤ cap ∧
    (net = cap ↔ ∀ x, 0 < w x → e (P n x) =
      posterior (joint w (fun s => (P 0 s,T s)) q) (P 0 x,T x)) := by
  let net := loss (joint w (P 0) q) d - loss (joint w (P n) q) e - ∑ t ∈ range n, price t
  let cap := penalty (joint w (P 0) q) D + excess (joint w (P 0) q) D d +
    acquired w q (P 0) T - ∑ t ∈ range n, price t
  have hr := transcript_update P O T hu ht
  have hc : cap - net = loss (joint w (P n) q) e - cond w q (fun s => (P 0 s,T s)) := by
    unfold cap net excess acquired
    rw [joint_decomposition hw (show Feasible (joint w (P 0) q) D from ⟨d,hd,hdv⟩)]
    ring
  have ha : cap - net = discarded w q (P 0) T (P n) + weightedKL (joint w (P n) q) e := by
    rw [hc, decomposition (joint_nonneg hw (P n) q) hev,conditional_joint,discarded]
    ring
  refine ⟨ha,sub_nonneg.mp (ha.symm ▸
    add_nonneg (discarded_nonneg hw hr q) (gibbs (joint_nonneg hw (P n) q) hev)),?_⟩
  rw [← reproduces_iff hw hr hev]
  change net = cap ↔ _
  rw [eq_comm, ← sub_eq_zero,hc,sub_eq_zero]

/-- A terminal fitted predictor cannot recoup a total price at least the
initial approximation and fitting gaps plus the transcript's conditional
entropy. The latter can overestimate target-specific evidence. -/
theorem fitted_stop (hw : ∀ x, 0 ≤ w x)
    (hd : d ∈ D) (hdv : Valid (joint w (P 0) q) d)
    (hev : Valid (joint w (P n) q) e) (T : X → Z)
    (hu : ∀ t < n, Update w (P t) (O t) (P (t+1)))
    (ht : ∀ t < n, Update w (P 0) T (O t)) (price : ℕ → ℝ)
    (hc : penalty (joint w (P 0) q) D + excess (joint w (P 0) q) D d +
      cond w T (P 0) ≤ ∑ t ∈ range n, price t) :
    loss (joint w (P 0) q) d ≤ loss (joint w (P n) q) e + ∑ t ∈ range n, price t := by
  have hb := (fitted_ceiling P O hw hd hdv hev T hu ht price).2.1
  linarith only [hb,hc,acquired_le hw (P 0) T q]

end Priced
end ShadeInfo.WorkAccess
