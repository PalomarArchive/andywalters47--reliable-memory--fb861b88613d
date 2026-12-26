module

public import RingTarget
public import Race.Goal

/-! Theorem 3.1 on the line and on every large ring from growth in blocks. The price of the spoiled blocks holds path by path,
so it can be charged under every law, in particular under the unrolled law of a ring. Rule, field and constants are those of
`RingTarget`. No independence of distant cells of the unrolled history is used. -/

@[expose] public section

namespace Gacs.Paper.RingRace
open MeasureTheory Eleven SelfOrg Lift21
open Strong.Full (ring h0 RingAccurate RemembersAll FullTarget)
open RingEnd (W)
open RingStrips (spent fundedOn reduce count)
open RingTarget
open scoped Classical ENNReal
noncomputable section
set_option linter.unusedSectionVars false

section Growth
variable {b : Bottom} {c : ℝ} (m : Trial b c) (ν : Measure (Sample b)) (u : Orbit b)

/-- The chance that a clean history does not arrive is within the share of the level, under every law. -/
theorem blocked_spent (n : ℕ) (x : ℤ) (f : Funded u m) (d : Sources u m) (g : Blocked m u n x) :
    ∃ E, spent m ν (zone b.plan n x) E (portion b.plan n c) ∧
      ∀ w, LocalInput m u n x w → ¬arrived u w n x → w ∈ E := by
  obtain ⟨s,N,⟨e,fair,low⟩,price,p,all⟩ := g
  obtain ⟨E,cost,mem⟩ := Many.failed_cost m u n x s.ruin fair low f d p
  rw [Fintype.card_fin] at cost
  refine ⟨E,Seven.insured_mono (Seven.pointwise ν cost) (Set.Subset.refl _)
    (Filter.Eventually.of_forall fun _ a => a) price,fun w l no => ?_⟩
  exact mem w ⟨l,no⟩ l (all w ⟨l,no⟩)

def SpentTrails :=
  ∀ k y, ∃ E, spent m ν (zone b.plan k y) E (portion b.plan k c) ∧
    ∀ w, LocalInput m u k y w → controlled m (shown u) k w y ∨ w ∈ E

theorem spentTrails (a : Margins c b.plan) (l : LocalTransport u m) (f : Funded u m) (d : Sources u m)
    (g : BlockedDevelopment m u) : SpentTrails m ν u := by
  intro k y
  obtain ⟨E,cost,mem⟩ := blocked_spent m ν u k y f d (g.pursue k y)
  refine ⟨E,cost,fun w e => ?_⟩
  by_cases v : arrived u w k y
  · exact Or.inl (completed m u k y a e v l (g.advance k y w e v) (g.origins k y w e v))
  · exact Or.inr (mem w e v)

/-- The charge for growth, for any law. -/
theorem growth_spent (hf : Ready b.plan) (f : Funded u m) (d : SpentTrails m ν u) (k : ℕ) (y : ℤ) :
    spent m ν (band b.plan (k+1) y) (residual m (shown u) k y) (θ c b.plan k) := by
  let t := Lift21.anchor b.plan k y
  choose D ap r using d k
  let E (i : ℕ) := D (t i)
  have a (i) (l : i ∈ targets) : spent m ν (band b.plan (k+1) y) (E i) (portion b.plan k c) := by
    refine reduce (ap (t i)) ?_ (Filter.Eventually.of_forall fun _ e => e) le_rfl
    have p := interior b.plan k y hf l
    have s : 0 ≤ span b.plan k := by unfold span; positivity
    intro z g
    have l := p.1.trans g.1
    have q := g.2.trans_le p.2
    unfold roomL at l
    unfold roomR at q
    exact ⟨le_trans (le_add_of_nonneg_right s) l, q.trans_le (sub_le_self _ s)⟩
  refine reduce (count a) (Set.Subset.refl _) (Filter.Eventually.of_forall ?_) (translates _ _ _)
  intro w miss
  by_contra v
  apply miss.2.2.2
  apply Lift21.cover
  intro i hi
  exact (r (t i) w (local_input m u k y hf f miss hi)).resolve_right fun g => v ⟨i,hi,g⟩

/-- Every strip of every level has its own reserve under ν. -/
theorem all_spent (hc : 1 < c) (hf : Ready b.plan) (f : Funded u m) (d : SpentTrails m ν u)
    (good : ∀ᵐ w ∂ν, w ∈ SelfOrg.starts m) (j : ℕ) : fundedOn m ν (shown u) j := by
  induction j with
  | zero => exact RingStrips.first_spent m ν _ good
  | succ i ih => exact RingStrips.step_spent m ν _ good i hc hf ih (growth_spent m ν u hf f d i)
end Growth

variable {b : Bottom} {c : ℝ} {o : Nineteen.Scheme b}

/-- What is asked of the machine, with growth in blocks. All of it speaks of trials on the line. -/
def Machine (d : ℝ) (g : Bottom) (u : Nineteen.Scheme g) : Prop :=
  Margins d g.plan ∧ ∃ s : Twenty.Hardware u, Twenty.Uniform u s ∧
    ∀ t : Trial g d, Twenty.Physical u s t ∧ LocalTransport (Nineteen.scheme u) t ∧
      BlockedDevelopment t (Nineteen.scheme u)

/-- Every law on the ring that starts right inherits all path facts. -/
theorem machine_ready (hc : 1 < c) (h : Machine c b o) (m : Trial b c) {N : ℕ} [NeZero N]
    {μ : Measure (Strong.Path (ZMod N) (b.q+1))} [IsProbabilityMeasure μ]
    (init : ∀ᵐ w ∂μ, w 0 = fun _ => b.init m.msg) : Ready' m o μ := by
  obtain ⟨a,v,k,r⟩ := h
  have z := Twenty.copies_present o v m (r m).1
  have cl := Twenty.clean o v m k (r m).1
  have src := copies_pay (Nineteen.scheme o) m z.1
  have f := funded (Nineteen.scheme o) m cl src
  have pr := both_laws (Nineteen.scheme o) m (r m).2.1 z.2
  have good : ∀ᵐ w ∂μ, Seven.Ring.unroll w ∈ SelfOrg.starts m := by
    filter_upwards [init] with w e
    change Seven.Ring.unroll w 0 = _
    simp only [Seven.Ring.unroll,e]
    rfl
  refine ⟨?_,all_spent m _ (Nineteen.scheme o) hc a.ready f
    (spentTrails m _ (Nineteen.scheme o) a (r m).2.1 f src (r m).2.2) ?_⟩
  · filter_upwards [good] with w e
    exact fun n => pr n _ e (f.history _ e n) (f.history _ e (n+1))
  · refine (ae_map_iff Seven.Ring.unroll_meas.aemeasurable ?_).mpr good
    have : SelfOrg.starts m = ⋂ x : ℤ, {w : Sample b | w 0 x = b.init m.msg} := by
      ext w; simp [SelfOrg.starts,funext_iff]
    rw [this]
    exact MeasurableSet.iInter fun x =>
      ((measurable_pi_apply x).comp (measurable_pi_apply 0)) (measurableSet_singleton _)

theorem line_of_machine (hc : 1 < c) (h : Machine c b o) : SelfOrg.LastEstimates b c := by
  refine last_of_color (shown (Nineteen.scheme o)) fun t => ?_
  obtain ⟨a,v,k,r⟩ := h
  have z := Twenty.copies_present o v t (r t).1
  have cl := Twenty.clean o v t k (r t).1
  have src := copies_pay (Nineteen.scheme o) t z.1
  have f := funded (Nineteen.scheme o) t cl src
  exact ⟨organization t _ hc a.ready (paidTransfer t _ a.ready f
    (paidTrails t _ a (r t).2.1 f src (r t).2.2)),
    coloring _ t f (both_laws _ t (r t).2.1 z.2)⟩

open Seven.Ring (unroll unroll_meas) in
/-- The end of the proof on lines and rings needs only this: the estimates on the line, and the path facts under
every law on a ring that starts right. How growth is priced does not matter here. -/
theorem all_of_ready (hc : 1 < c) (hf : Ready b.plan) (line : SelfOrg.LastEstimates b c)
    (ready : ∀ (m : Trial b c) {N : ℕ} [NeZero N] {μ : Measure (Strong.Path (ZMod N) (b.q+1))} [IsProbabilityMeasure μ],
      (∀ᵐ w ∂μ, w 0 = fun _ => b.init m.msg) → Ready' m o μ) :
    RemembersAll (Seven.fair b.tr) b.color c := by
  obtain ⟨l,lp,l1,_⟩ := limit_bounds c b.plan
  obtain ⟨c₂,δ,N₀,hc₂,δp,δ1,N0,noise⟩ := RingEnd.noise_term b.plan hf
  let C₀ := 2*constant c b.plan/limit c b.plan
  let C' : ℝ := (W+1)*(Twelve.span₀+16)
  have C0p : 0 < C₀ := by positivity
  have Cp : 1 ≤ C' := by
    have : (0:ℝ) ≤ W := by positivity
    have : (0:ℝ) ≤ Twelve.span₀ := by positivity
    simp only [C']; nlinarith
  refine ⟨C₀+C',min δ ((limit c b.plan)^2),c₂,N₀,by linarith,lt_min δp (by positivity),
    (min_le_left _ _).trans δ1,hc₂,N0,fun s => ⟨b.init s,b.initial s,fun ε e small => ?_⟩⟩
  have small₁ := small.trans (min_le_left _ _)
  have small₂ := small.trans (min_le_right _ _)
  have ql : ε/(limit c b.plan)^2 ≤ 1 := (div_le_one (by positivity)).mpr small₂
  have qe : ε/(limit c b.plan)^2*(limit c b.plan)^2 = ε := div_mul_cancel₀ _ (by positivity)
  constructor
  · intro μ r x t tp
    have := r.1
    obtain ⟨n,cut⟩ := cutoff b.plan t tp
    obtain ⟨F,Y,a⟩ := line s (limit c b.plan) lp le_rfl (ε/(limit c b.plan)^2) (by positivity) ql
      ⟨Seven.fair b.tr,ε,e.le⟩ ⟨rfl,qe.ge⟩ μ r x t n cut
    have := accuracy μ b.plan c n hc hf e small₂ cut a
    refine this.trans_le ?_
    have : 0 ≤ C'*ε := by positivity
    change _ + C₀*ε ≤ _
    linarith [add_mul C₀ C' ε]
  · intro N hN μ r x t tp
    have : NeZero N := ⟨by omega⟩
    have := r.1
    obtain ⟨m,ms,mη,mr,mm⟩ := trial_exists (b := b) (c := c) s lp le_rfl
      (show 0 < ε/(limit c b.plan)^2 by positivity) ql e.le qe.ge
    have root : √ε ≤ limit c b.plan := Real.sqrt_le_iff.mpr ⟨lp.le,small₂⟩
    obtain ⟨m',_,mη',mr',mm'⟩ := trial_exists (b := b) (c := c) s (Real.sqrt_pos.mpr e) root
      zero_lt_one le_rfl e.le (by rw [one_mul,Real.sq_sqrt e.le])
    have r' : Seven.Wide.Obeys (Seven.Ring.ring N) m.matrix μ := by rw [mm]; exact r.2.2
    have g : Ready' m o μ := ready m (by rw [ms]; exact r.2.1)
    obtain ⟨K,k,lo,hi,price⟩ := noise N hN
    have fits : ∀ j ≤ K, W*B b.plan.R j ≤ N := fun j jk =>
      (Nat.mul_le_mul_left _ (monotone_nat_of_le_succ
        (fun i => by have := RingEnd.B_next b.plan i; omega) jk)).trans lo
    obtain ⟨y,rfl⟩ := ZMod.intCast_surjective x
    have same : {w : Strong.Path (ZMod N) (b.q+1) | Strong.read b.color (w t (y:ZMod N)) ≠ s} =
        unroll ⁻¹' wrong b m.msg y t := by rw [ms]; rfl
    rw [same]
    obtain ⟨n,cut⟩ := cutoff b.plan t tp
    have hN' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
    have t1 : 0 < (t:ℝ) := by exact_mod_cast tp
    have n1 : 0 < (N:ℝ)^(-c) := Real.rpow_pos_of_pos hN' _
    have t2 : 0 < (t:ℝ)^(-c) := Real.rpow_pos_of_pos t1 _
    have h1 : 0 < ε^h0 N c₂ := Real.rpow_pos_of_pos e _
    have s1 : 0 ≤ (t:ℝ)*ε^h0 N c₂ := (mul_pos t1 h1).le
    rw [mul_assoc (C₀+C') (t:ℝ)]
    by_cases big : n ≤ K
    · exact gather_early (early r' g hc hf e small₂ mη mr y cut fun j jn => fits j (jn.trans big))
        C0p.le Cp n1.le e.le s1 rfl
    · have L := late r' g hc hf e small₂ mη mr m' (mm'.trans mm.symm) mη' mr' k y cut
        (not_le.mp big) fits hi
      have pr := mul_le_mul_of_nonneg_left (price ε e small₁)
        (mul_nonneg (zero_le_one.trans Cp) t1.le)
      have same : RingEnd.h0 N c₂ = h0 N c₂ := rfl
      rw [same,mul_assoc C' (t:ℝ) (ε^h0 N c₂)] at pr
      exact gather_late (L.trans (add_le_add_right pr _)) C0p.le Cp n1.le t2 e.le s1 rfl

theorem all_of_machine (hc : 1 < c) (h : Machine c b o) : RemembersAll (Seven.fair b.tr) b.color c :=
  all_of_ready hc h.1.ready (line_of_machine hc h) fun m _ _ _ _ init => machine_ready hc h m init

/-- **Theorem 3.1 on the line and on every large ring, by one rule, from growth in blocks and the color field.** -/
theorem full (grow : Race.BlockGrowth) (origin : Race.OriginTrace) : FullTarget := by
  intro d hd
  let a : Frontier.Goal := ⟨d,hd⟩
  exact ⟨_,1,_,_,all_of_machine hd (o := (Frontier.Assembly.receiver.design a).qread)
    ⟨Frontier.Assembly.receiver.margins a,Frontier.Assembly.receiver.hardware a,Frontier.Assembly.receiver.uniformAt a,
      fun t => ⟨Race.base.physical a t,Race.base.localTransport a t,Race.blockDevelopment grow origin a t⟩⟩⟩

end
end Gacs.Paper.RingRace
#print axioms Gacs.Paper.RingRace.full
