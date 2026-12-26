module

public import Mine.TracesBacked
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! The stored depth of a donor is a chain of links read at dates going back two dwells a pitch. If no band
member is lost from then until four dwells after the birth, the whole chain stands at once, and the newborn is
anchored from birth. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n : ℕ} {a b c g o s t u v w z E T : Time}
  {e : j.RecoveryWindow} {r : Rims j.s}

/-- A stored Member wish was announced at the read that wrote it. -/
theorem wish_read {i : Ten.Input (Control.S j.s)} {z : Control.D j.s} {q : Bool} (rule : Control.Follows i z)
    (occ : z.kind ≠ .vac) (showing : z.repair.wish q = .member) : Control.announces i q := by
  obtain ⟨x,rfl⟩ := rule.on occ
  rw [Control.put_repair] at showing
  simp only [Control.D.repair,Control.D.actor,Control.assembled] at showing
  by_cases c : Control.wishStep i q = Kind.member
  · exact (Control.wish_member i q).mp c
  cases q <;> simp [c] at showing

section
variable (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
  (lane : e.Bay r) (seen : e.planted r c (dusk j v)) (Td : T ≤ dusk j v) (gd : dawn j v+j.s.high ≤ g)
  (old : ∀ k t w, r.L ≤ k → k < r.R → g < w → w ≤ T → e.original v k w →
    PhysicalRead j.A (Seventeen.baseAt j.A e.y k) t w → ¬e.orders k t)
include q f init big lane seen Td gd old

omit lane seen old in
/-- One step back along the stored depth. -/
theorem Urgent.depth_link {dir : Bool} (on : k < j.s.Q) (on' : m < j.s.Q)
    (eq : near j.A (Seventeen.baseAt j.A e.y k) dir = Seventeen.baseAt j.A e.y m)
    (lo : g+2*j.s.high ≤ s) (hi : s ≤ T) (live : member j.A (Seventeen.baseAt j.A e.y k) s)
    (deep : n+1 < depthAt j.A (Seventeen.baseAt j.A e.y k) s dir) :
    ∃ u < s, s < u+2*j.s.high ∧ member j.A (Seventeen.baseAt j.A e.y k) u ∧
      member j.A (Seventeen.baseAt j.A e.y m) u ∧ j.contact (Seventeen.baseAt j.A e.y k) dir u ∧
      n < depthAt j.A (Seventeen.baseAt j.A e.y m) u dir := by
  have hi' := hi.trans Td
  have low : v+45560*j.s.high ≤ g :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) v).trans (le_self_add.trans gd)
  have test₀ := q.early_tests on (hi'.trans (dusk_room j v))
  have test₁ := q.early_tests on' (hi'.trans (dusk_room j v))
  have warm : j.A.M.P.upper ≤ s := by
    refine le_trans ?_ (le_add_self.trans lo)
    exact le_mul_of_one_le_left zero_le (by norm_num)
  have act : (atCell j.A ⟨Seventeen.baseAt j.A e.y k,s⟩).kind.live := by
    change (j.A.F (j.A.h (Seventeen.baseAt j.A e.y k) s)).kind.live
    rw [show (j.A.F (j.A.h (Seventeen.baseAt j.A e.y k) s)).kind = .member from live]
    trivial
  obtain ⟨u,us,su,made,far,sib,inner⟩ := Seventeen.watched j.ground (actualStrict j).watch
    (Support.inspect test₀ (low.trans (le_self_add.trans lo)) le_rfl) act warm deep
  have gu : g ≤ u := le_of_add_le_add_right (lo.trans su.le)
  have here : member j.A (Seventeen.baseAt j.A e.y k) u := by
    by_contra no
    rcases (j.protocol f).table.switch _ _ (Gap15.Table.vertical made sib.1 act) with b₁|b₁
    · exact no (b₁.1.trans live)
    exact (q.old_young f init big on hi' u (low.trans gu) us.le no sib.1).ne (Fifteen.finish_survives b₁ act).1
  have there : member j.A (Seventeen.baseAt j.A e.y m) u := by
    have back : near j.A (Seventeen.baseAt j.A e.y m) (!dir) = Seventeen.baseAt j.A e.y k := by
      rw [←eq,opposite_pitch]
    have claim := actual_peer (j:= !dir) test₁ j.ground (j.protocol f).table (low.trans gu) us.le
      (q.old_young f init big on' hi')
    rw [back,Bool.not_not] at claim
    rw [eq] at sib
    exact claim here inner sib
  exact ⟨u,us,su,here,there,sib,by rwa [eq] at far⟩

variable (still : ∀ n t w, e.Loss r v T n t w → g < w → E < w) (ET : E ≤ T)
include still ET

/-- With no loss from g to E a tie stays up to E. -/
theorem Urgent.tie_still (kl : r.L ≤ k+1) (kr : k < r.R) (lo : g ≤ z) (zE : z ≤ E) (link : e.tied k z) :
    e.tied k E := by
  by_contra cut
  obtain ⟨n,t,w,-,loss,zw,wo⟩ := q.tie_cut f init big lane seen Td gd old kl kr lo zE ET link cut
  exact (still n t w loss (lo.trans_lt zw)).not_ge wo

theorem Urgent.depth_right (N : ℕ) : ∀ k s, r.L ≤ k → k+N = r.R → g+((N:ℕ):Time)*(2*j.s.high) ≤ s → s ≤ E →
    member j.A (Seventeen.baseAt j.A e.y k) s → N < depthAt j.A (Seventeen.baseAt j.A e.y k) s true →
    e.toRight r k E := by
  have hh := lane.h
  induction N with
  | zero => intro k s kl kr _ _ _ _ m km mr; omega
  | succ N ih =>
    intro k s kl kr lo sE live deep
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at lo
    obtain ⟨u,us,su,here,there,meet,far⟩ := q.depth_link f init big Td gd (k:=k) (m:=k+1) (by omega) (by omega)
      (forward_site j.A e.y k) ((add_le_add_left le_self_add _).trans lo) (sE.trans ET) live deep
    have gu : g+((N:ℕ):Time)*(2*j.s.high) ≤ u := le_of_add_le_add_right (lo.trans su.le)
    intro m km mr
    rcases Nat.lt_or_ge k m with inner|last
    · exact ih (k+1) u (by omega) (by omega) gu (us.le.trans sE) there far m inner mr
    obtain rfl : m = k := by omega
    exact q.tie_still f init big lane seen Td gd old still ET (by omega) mr (le_self_add.trans gu)
      (us.le.trans sE) ⟨here,there,joint_contact.mpr meet⟩

theorem Urgent.depth_left (N : ℕ) : ∀ k s, k < r.R → k+1 = r.L+N → g+((N:ℕ):Time)*(2*j.s.high) ≤ s → s ≤ E →
    member j.A (Seventeen.baseAt j.A e.y k) s → N < depthAt j.A (Seventeen.baseAt j.A e.y k) s false →
    e.toLeft r k E := by
  have hh := lane.h
  have ll := lane.l
  induction N with
  | zero => intro k s kr kl _ _ _ _ m ml mk; omega
  | succ N ih =>
    intro k s kr kl lo sE live deep
    obtain ⟨k,rfl⟩ : ∃ n, k = n+1 := ⟨k-1,by omega⟩
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at lo
    obtain ⟨u,us,su,here,there,meet,far⟩ := q.depth_link f init big Td gd (k:=k+1) (m:=k) (by omega) (by omega)
      (prior_site j.A e.y k) ((add_le_add_left le_self_add _).trans lo) (sE.trans ET) live deep
    have gu : g+((N:ℕ):Time)*(2*j.s.high) ≤ u := le_of_add_le_add_right (lo.trans su.le)
    intro m ml mk
    rcases Nat.lt_or_ge m k with inner|last
    · exact ih k u (by omega) (by omega) gu (us.le.trans sE) there far m ml inner
    obtain rfl : m = k := by omega
    exact q.tie_still f init big lane seen Td gd old still ET (by omega) (by omega) (le_self_add.trans gu)
      (us.le.trans sE) ⟨there,here,joint_back.mpr meet⟩
end

/-- A refill of the band is anchored from birth if no band member is lost from 46 dwells before the birth until
four dwells after it. -/
theorem Urgent.anchored_of_still (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (lane : e.Bay r) (seen : e.planted r c (dusk j v))
    (kl : r.L ≤ k) (kr : k < r.R) (hw : w ≤ dusk j v) (h : e.Refill v k a t w)
    (late : dawn j v+j.s.high ≤ g) (ga : g+46*j.s.high ≤ a) (loyal : e.unretired r v g w)
    (still : ∀ n t' w', e.Loss r v w n t' w' → g < w' → a+4*j.s.high < w') : e.anchored r k a := by
  have ll := lane.l
  have hh := lane.h
  have on : k < j.s.Q := by omega
  have thin : r.R ≤ r.L+21 := by
    have := r.middle (by omega) (by omega)
    unfold delta at this
    omega
  have loss := q.refill_loss f init big lane seen hw kl kr le_rfl h
  obtain ⟨dir,u,grant⟩ := h.born
  have long : a+260*j.s.high < t := last_margin h.run (born_full f grant).ge (q.loss_ready lane hw loss).1
  have big' {s t : Time} (st : s ≤ t) (z : Time) : z+s*j.s.high ≤ z+t*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right st zero_le) _
  have at₀ : a+4*j.s.high ≤ t := (big' (by norm_num) a).trans long.le
  have tw := h.act.before.le
  have aw : a+4*j.s.high ≤ w := at₀.trans tw
  have new : member j.A (Seventeen.baseAt j.A e.y k) a := h.run.live a ⟨le_rfl,h.run.first⟩
  obtain ⟨-,-,can,wish,-⟩ := grant.born.issued new (j.protocol f).heal
  have gu : g+45*j.s.high ≤ u := by
    refine le_of_add_le_add_right (a:=j.s.high) (le_trans (le_of_eq ?_) (ga.trans grant.short.le))
    ring
  have low : v+45560*j.s.high ≤ g := (big' (by norm_num) v).trans (le_self_add.trans late)
  have gu' : g ≤ u := le_self_add.trans gu
  have ua := grant.before.le
  have ud : u ≤ dusk j v := (ua.trans (le_self_add.trans aw)).trans hw
  have meet := (grant.parent j.ground (j.protocol f)
    (tests_narrow (q.early_tests on ((tw.trans hw).trans (dusk_room j v))) (low.trans gu') le_rfl)
    grant.before h.run.first).2
  -- the donor m, and its depth at the read before the offer
  have donor {m : ℕ} (on' : m < j.s.Q) (eq : near j.A (Seventeen.baseAt j.A e.y k) dir = Seventeen.baseAt j.A e.y m) :
      member j.A (Seventeen.baseAt j.A e.y m) a ∧ ∃ s, g+43*j.s.high ≤ s ∧ s ≤ a ∧
        member j.A (Seventeen.baseAt j.A e.y m) s ∧ 21 < depthAt j.A (Seventeen.baseAt j.A e.y m) s dir := by
    rw [eq] at can wish
    have here : member j.A (Seventeen.baseAt j.A e.y m) u := (actor_kind _).symm.trans can.1
    have act : (j.A.F (j.A.h (Seventeen.baseAt j.A e.y m) u)).kind.live := by
      rw [show (j.A.F (j.A.h (Seventeen.baseAt j.A e.y m) u)).kind = .member from here]; trivial
    refine ⟨?_,?_⟩
    · by_contra no
      by_cases band : r.L ≤ m ∧ m < r.R
      · obtain ⟨t',w',l,uw,wa,-⟩ := q.loss_between f init big lane seen hw late loyal band.1 band.2 gu' ua
          (le_self_add.trans aw) here no
        exact (still _ _ _ l (gu'.trans_lt uw)).not_ge (wa.trans le_self_add)
      exact no (q.outer seen on' (by omega) ((le_self_add.trans late).trans (gu'.trans ua))
        ((le_self_add.trans aw).trans hw))
    obtain ⟨s,su,us,made⟩ := recent_input j.ground
      (Support.inspect (q.early_tests on' (ud.trans (dusk_room j v))) (low.trans gu') le_rfl) act (by
        refine le_trans ?_ (le_add_self.trans gu)
        exact le_mul_of_one_le_left zero_le (by norm_num))
    have rule : Control.Follows (j.readControl (Seventeen.baseAt j.A e.y m) s)
      (j.cell (j.A.h (Seventeen.baseAt j.A e.y m) u)).2 := j.physical (atTime j.A.h s) _ _ made
    have ann := wish_read rule (by
      intro no
      exact Kind.noConfusion ((show Kind.member = Kind.vac from here.symm.trans no))) wish
    refine ⟨s,?_,su.le.trans ua,ann.1.2.1,?_⟩
    · refine le_of_add_le_add_right (a:=2*j.s.high) (le_trans (le_of_eq ?_) (gu.trans us.le))
      ring
    have := ann.2.1
    rw [Bool.not_not] at this
    exact this
  have back (N : ℕ) (hN : N ≤ 20) {s : Time} (hs : g+43*j.s.high ≤ s) : g+((N:ℕ):Time)*(2*j.s.high) ≤ s := by
    refine le_trans ?_ hs
    rw [←mul_assoc]
    refine big' ?_ g
    have : ((N:ℕ):Time) ≤ 20 := by exact_mod_cast hN
    calc ((N:ℕ):Time)*2 ≤ 20*2 := mul_le_mul_of_nonneg_right this zero_le
      _ ≤ 43 := by norm_num
  have ga' : g ≤ a := gu'.trans ua
  cases dir
  · right
    obtain ⟨n,rfl⟩ : ∃ n, k = n+1 := ⟨k-1,by omega⟩
    obtain ⟨there,s,gs,sa,ms,deep⟩ := donor (m:=n) (by omega) (prior_site j.A e.y n)
    intro z hz m ml mk
    have still' : ∀ n t' w', e.Loss r v w n t' w' → g < w' → z < w' := fun n t' w' l x => hz.2.trans_lt (still n t' w' l x)
    have zw := hz.2.trans aw
    rcases Nat.lt_or_ge m n with inner|last
    · exact q.depth_left f init big lane seen hw late loyal still' zw (n+1-r.L) n s (by omega) (by omega)
        (back _ (by omega) gs) (sa.trans hz.1) ms (lt_of_le_of_lt (by omega) deep) m ml inner
    obtain rfl : m = n := by omega
    exact q.tie_still f init big lane seen hw late loyal still' zw (by omega) (by omega) ga' hz.1
      ⟨there,new,joint_back.mpr meet⟩
  left
  obtain ⟨there,s,gs,sa,ms,deep⟩ := donor (m:=k+1) (by omega) (forward_site j.A e.y k)
  intro z hz m km mr
  have still' : ∀ n t' w', e.Loss r v w n t' w' → g < w' → z < w' := fun n t' w' l x => hz.2.trans_lt (still n t' w' l x)
  have zw := hz.2.trans aw
  rcases Nat.lt_or_ge k m with inner|last
  · exact q.depth_right f init big lane seen hw late loyal still' zw (r.R-(k+1)) (k+1) s (by omega) (by omega)
      (back _ (by omega) gs) (sa.trans hz.1) ms (lt_of_le_of_lt (by omega) deep) m inner mr
  obtain rfl : m = k := by omega
  exact q.tie_still f init big lane seen hw late loyal still' zw (by omega) mr ga' hz.1
    ⟨new,there,joint_contact.mpr meet⟩

/-- A quiet birth: from 46 dwells before it until four dwells after it no band member is lost, and no original
band member retires until the refill itself is lost. -/
def quietBirth (e : j.RecoveryWindow) (r : Rims j.s) (v a w : Time) : Prop :=
  ∃ g, dawn j v+j.s.high ≤ g ∧ g+46*j.s.high ≤ a ∧ e.unretired r v g w ∧
    ∀ n t' w', e.Loss r v w n t' w' → g < w' → a+4*j.s.high < w'

/-- `Anchors`, asked only of refills whose birth was not quiet. -/
def Crowds (e : j.RecoveryWindow) (r : Rims j.s) (v : Time) (T : Finset Time) : Prop :=
  ∀ {k a t w}, r.L ≤ k → k < r.R → w ≤ dusk j v → e.Refill v k a t w → ¬e.quietBirth r v a w → ∀ side,
    ¬supportsAt (Control.cells (j.readControl (Seventeen.baseAt j.A e.y k) t)) side →
      ((j.readControl (Seventeen.baseAt j.A e.y k) t).center.2.depth (!side)).val ≤ delta →
        e.nearRoot r v T (grace r k) w ∨ ∃ g, a ≤ g ∧ g+62*j.s.high ≤ t ∧ e.anchored r k g ∧ e.unretired r v g w

theorem Urgent.anchors_of_crowds (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (lane : e.Bay r) (seen : e.planted r c (dusk j v)) {T : Finset Time}
    (h : e.Crowds r v T) : e.Anchors r v T := by
  intro k a t w kl kr hw l side bare thin
  by_cases calm : e.quietBirth r v a w
  · obtain ⟨g,late,ga,loyal,still⟩ := calm
    have loss := q.refill_loss f init big lane seen hw kl kr le_rfl l
    have long : a+260*j.s.high < t := by
      obtain ⟨dir,u,born⟩ := l.born
      exact last_margin l.run (born_full f born).ge (q.loss_ready lane hw loss).1
    refine .inr ⟨a,le_rfl,(add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) a).trans long.le,
      q.anchored_of_still f init big lane seen kl kr hw l late ga loyal still,fun k t w' l r x => ?_⟩
    exact loyal k t w' l r ((le_self_add.trans ga).trans_lt x)
  exact h kl kr hw l calm side bare thin

/-- The facts about single refills that are still open. -/
structure CrowdFacts (e : j.RecoveryWindow) (r : Rims j.s) (v : Time) (T : Finset Time) : Prop where
  crowds : e.Crowds r v T
  tips : ∀ {k a t w s}, r.L ≤ k → k < r.R → w ≤ dusk j v → ∀ (h : e.Refill v k a t w), h.openOn s →
    (∃ o ∈ Set.Icc a t,
      (j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) o)).healing.val = healSpan) → e.nearRoot r v T 1172 w
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical
noncomputable section

/-- `BayFirm` with anchors asked only after a birth that was not quiet. -/
def BayCrowd : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r →
      offEnds e → ¬e.lit v → ∀ r', Inlet e r' →
        e.planted r' a (lastDate j v) ∧ (e.planted r' a (lastDate j v) →
          ∃ T : Finset Time, T.card ≤ 2 ∧ e.CrowdFacts r' v T)

theorem firm_of_crowd (work : BayCrowd) : BayFirm := by
  intro g j init e req i v a b r rem off dark r' shape
  obtain ⟨out,rest⟩ := work g j init e req rem off dark r' shape
  refine ⟨out,fun seen => ?_⟩
  obtain ⟨T,two,facts⟩ := rest seen
  have dl : dusk j v ≤ lastDate j v := (dusk_last j v) ▸ le_self_add
  exact ⟨T,two,rem.toUrgent.anchors_of_crowds (Stage.paid (Assembly.receiver.room g) j) init
    (le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)) shape.bay
    (fun k o z y => seen k o z ⟨y.1,y.2.trans dl⟩) facts.crowds,facts.tips⟩

theorem actual_of_six_crowd (work : BayCrowd) (duel : EndDuel) (tight : NearBrinkArm) (reach : NearReachStill)
    (c : NearGaps) (d : NearEndSeams) : actualOn ‹_› :=
  actual_of_six_firm (firm_of_crowd work) duel tight reach c d
end
end Gacs.Paper.Frontier.GTargets
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.anchored_of_still
#print axioms Gacs.Paper.Frontier.GTargets.actual_of_six_crowd
