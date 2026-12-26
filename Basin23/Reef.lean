module

public import Basin23.Seed
public import Gacs.Paper.Frontier.WorkBandFork

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Soundings
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Seventeen.Locus Stage.Pending WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter
open WorkBand.Cycle.Shelter.Duet WorkBand.Cycle.Shelter.Duet.FirstInk
open Ridge Ridge.Barrier Damage Stage.Doom Stage.Ballot
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4800
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New}
  {init : j.startBirth} {r : Row j e} {b d t a : Time} {X : ℤ}

open Gacs.Paper.Uniform Live Live.Access Live.Desk Template Live.Parity
open Systematic Caller.Field 
variable {U w u q : Time}

/-- The repeated-label case is impossible on a wholly clean prefix, without
the damaged-pass agreement needed for the full wait bound. -/
theorem firstReadOnly (init : j.startBirth) (p : j.Pending)
    (start : p.u = u+3*j.s.high) (active : captures j.r j.h p.y u)
    (dry : j.clearBand p.y (leadIn j.s u) p.v)
    (d : p.Record p.v w q) : w ≤ u+20000000000000*halfRead j.s := by
  by_contra! later
  let inst := Ribbon.receiver305 g
  have room := Assembly.receiver.room g
  have f := Stage.paid room j
  have H := Span.wide j
  have hi := Damage.positive j.s
  have late : ¬p.roomAt w := by
    intro early
    unfold Pending.roomAt at early
    rw [start] at early
    have eq : (bridgeLimit j.s:Time)*j.s.high=10000000000000*halfRead j.s := by
      unfold bridgeLimit halfRead
      push_cast
      ring
    rw [eq] at early
    rify at early H later hi
    linarith only [early,H,later,hi]
  obtain ⟨u₀,z₀,s⟩ := d.successive room init late
  have uw : u < w := lt_of_le_of_lt le_self_add later
  have paid : u ≤ u₀ := le_of_not_gt fun h =>
    uw.ne (s.next u h (uw.le.trans d.order) active)
  have dry₀ : j.clearBand p.y (leadIn j.s u₀) w := by
    intro x h t l v
    have q : leadIn j.s u ≤ leadIn j.s u₀ := tsub_le_tsub_right paid _
    apply dry x h t (q.trans_lt l) (v.trans (add_le_add_left d.order _))
  obtain ⟨t,_,go,miss⟩ := repeatedInput inst j p f room s dry₀ d.order
  have path : Stretch j p.y (seedAt j.s u₀) t (j.s.Q/2) :=
    ⟨(p.body f go.1.2).localize,room_of_width _ room,(Caller.early p s s.initial).opening,
      Caller.firstTime p s go,go.2.2⟩
  have here : u₀ ∈ Set.Icc (seedAt j.s u₀) t :=
    ⟨le_self_add.trans (seed_date s.initial).le,go.1.1⟩
  exact miss ⟨_,congrArg (fun x : j.U.S => x.2.1)
    (machineHome inst j path here s.repeated.old.1.1 s.repeated.active),actualFeeds inst j path⟩


theorem owner_of_link {o Y : ℤ} (own : LastOwner (g:=g) j o Y b t)
    (links : linkedDates j.r j.h o w a) (ta : t ≤ a) : b ≤ w := by
  by_contra! wb
  have H := Span.wide j
  have hi := Damage.positive j.s
  have off : (Nineteen.lookback j.s:Time) = 2*halfRead j.s := by
    unfold Nineteen.lookback halfRead Level.high
    push_cast
    ring
  have on : 0 < j.s.Q := by have := stockWidth j; omega
  let q := max w (b-j.s.high)
  have qb : q < b := max_lt wb (tsub_lt_self (lt_of_le_of_lt zero_le wb) hi)
  have bq : b ≤ q + j.s.high := tsub_le_iff_right.mp (le_max_right _ _)
  obtain ⟨l,_,lq,ql,cand⟩ := links q ⟨le_max_left _ _,qb.le.trans (own.2.1.trans ta)⟩
  rw [off] at ql
  apply own.1.2 _ _ (lq.trans_lt qb) _ (Sprout.stamped cand.2.2 on)
  rw [mul_assoc]
  change b ≤ l + 600*halfRead j.s
  rify at ql bq hi H ⊢
  linarith only [bq,ql,hi,H]

theorem prefixSafe (p : Slot r init) (endAt : a+20*j.s.high = r.z)
    (far : p.s.summit + 1100000000000000000000000000*halfRead j.s < r.z) :
    j.clearBand r.o (leadIn j.s p.p.u) a := by
  have fee := Stage.passage_room j.s (Assembly.receiver.room g)
  have size := Tide.large_half j
  have pos := Damage.positive j.s
  have debt := r.cost
  have hand := p.soon
  have gap : e.a+j.s.next.high < e.v := e.late
  have right : e.v ≤ e.a+2*j.s.next.high := e.soon
  have guard : j.protectedBand r.o e.a (leadIn j.s p.p.u) e.v := by
    apply j.flank_watch e.wideAt r.near
    · have pay : p.p.u ≤ leadIn j.s p.p.u+3*j.s.high := le_tsub_add
      rify at debt hand gap size pos fee pay ⊢
      linarith only [debt,hand,gap,size,pos,fee,pay]
    · rify at right size pos fee ⊢
      linarith only [right,size,pos,fee]
  have room := summitRoom p
  have ae := ((le_self_add.trans endAt.le).trans (le_self_add.trans r.offset)).trans r.signal.1.le
  have mark : j.strike r.o (leadIn j.s p.p.u) e.v r.x r.z := by
    refine ⟨r.reachAt,?_,le_self_add.trans (r.offset.trans (r.signal.1.le.trans le_self_add)), r.hit⟩
    exact (show leadIn j.s p.p.u ≤ p.p.u from tsub_le_self).trans_lt
      ((le_self_add.trans room).trans_lt ((le_self_add.trans_lt far).trans_le le_self_add))
  intro y hy v lo tv h
  have mark' : j.strike r.o (leadIn j.s p.p.u) e.v y v :=
    ⟨hy,lo,tv.trans (add_le_add_left ae _),h⟩
  have clash := (j.near_hit guard mark mark').2.2
  rify at endAt clash tv pos ⊢
  linarith only [endAt,clash,tv,pos]
theorem summitLong (p : Slot r init) :
    p.p.u + 30000000000000 * halfRead j.s ≤ p.s.summit := by
  by_contra! fast
  have pre := p.s.above
  have H := stockWidth j
  have R := Thrust.readRoom j
  have lo : (stateRow j.r j.h p.p.y p.p.u p.s.pivot).age.val + 4223 ≤ j.s.Q := pre.start
  have hi := pre.summit
  unfold Stage.beforeEnd at hi
  have span : p.s.summit ≤ p.p.u + ((30000000000000 * j.s.Q : ℕ) : Time) * j.s.high := by
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
    exact fast.le
  have cost := j.body_drift (n:=30000000000000*j.s.Q) pre.life span
    (fun u h => (pre.measured u h).2.1)
  change (stateRow j.r j.h p.p.y p.s.summit p.s.pivot).age.val ≤
    (stateRow j.r j.h p.p.y p.p.u p.s.pivot).age.val+2*(30000000000000*j.s.Q)+2 at cost
  omega

/-- An old task used by on_switch has had the SAME present letter through
the disputed date. This pays the summit date even if a different capture is later. -/
theorem switchNear (p : Slot r init) (k : j.Task) (launch : p.p.u = k.u)
    (kv : U < k.v) (guard : Harbor.nearGuard j r.o k.a)
    (left : r.z ≤ U) (live : j.U.L.present (decoded j.r j.h r.o U))
    (same : ∀ t ∈ Set.Icc k.u U, decoded j.r j.h r.o t = decoded j.r j.h r.o U) :
    r.z ≤ p.s.summit + 1100000000000000000000000000*halfRead j.s := by
  by_contra! far
  have room := summitLong p
  have H := Span.wide j
  have hi := Damage.positive j.s
  have bp := Thrust.positive j
  obtain ⟨a,endAt⟩ := exists_add_of_le (show 20*j.s.high ≤ r.z by
    rify at far H hi ⊢
    linarith only [far,H,hi,NNReal.coe_nonneg p.s.summit])
  rw [add_comm] at endAt;symm at endAt
  have before : p.p.u+3*j.s.high ≤ a := by
    rify at room far endAt H hi ⊢
    linarith only [room,far,endAt,H,hi]
  have aU : a ≤ U := (le_self_add.trans endAt.le).trans left
  have start : k.a ≤ p.p.u := (Twenty.first j.r j.h k.event).1.trans launch.ge
  have ready : k.u ≤ p.p.u+3*j.s.high := launch.ge.trans le_self_add
  have occupied : j.U.L.present (decoded j.r j.h r.o (p.p.u+3*j.s.high)) := by
    exact (congrArg j.U.L.present (same (p.p.u+3*j.s.high) ⟨ready,before.trans aU⟩)).mpr live
  have stop : a+3*j.s.high ≤ k.a+3*j.s.next.high := by
    have bound : a ≤ k.a+2*j.s.next.high := ((aU.trans kv.le).trans k.event.2.2.2)
    have fee := Stage.passage_room j.s (Assembly.receiver.room g)
    rify at fee H hi bound ⊢
    linarith only [bound,fee,H,hi]
  obtain ⟨m,near,whole⟩ := guard
  let P : j.Pending :=
    ⟨m,r.o,k.a,p.p.u+3*j.s.high,a,
      ⟨whole,near, add_le_add_left start _,stop,occupied⟩,
      before,fun t l u => (same t ⟨ready.trans l,u.trans aU⟩).trans
        (same _ ⟨ready,before.trans aU⟩).symm⟩
  obtain ⟨w,t,d⟩ := P.recalled P.order le_rfl
  have cap : captures j.r j.h r.o p.p.u := by rw [←p.home];exact p.cap
  have dry := prefixSafe p endAt far
  have paid := firstReadOnly init P (u:=p.p.u) rfl cap dry d
  let v := p.p.u+20000000000000*halfRead j.s
  change w ≤ v at paid
  have pv : p.p.u ≤ v := le_self_add
  have lower : v+2000*halfRead j.s ≤ p.s.summit := by
    unfold v
    rify at room bp ⊢
    linarith only [room,bp]
  have ta : t ≤ a := d.last.1
  have actual : candidate j.r j.h r.o t := d.last.2.2.1
  have mem : belonging j.A p.p.y (Splice.pitch j r.o 0) t := by
    rw [p.home]
    exact Sprout.stamped actual.2.2 (show 0 < j.s.Q by have := stockWidth j;omega)
  have safe : j.clearBand p.p.y (v+18*j.s.high) t := by
    rw [p.home]
    intro y h q lo up
    exact dry y h q ((tsub_le_self.trans (pv.trans le_self_add)).trans_lt lo)
      (up.trans (add_le_add_left ta _))
  have bound := Thrust.summitPrice (z:=v) init p.p p.s (pv.trans le_self_add) lower safe mem
    (by
      rw [p.home]
      intro b l u hc
      have vw : w < b := by
        rify at l paid hi ⊢
        linarith only [l,paid,hi]
      exact d.no_new vw ((le_self_add.trans u).trans ta) hc)
    (by
      rw [p.home]
      intro Y b own
      have bw := owner_of_link own (show linkedDates j.r j.h r.o w a from d.linked) ta
      rify at bw paid hi ⊢
      linarith only [bw,paid,hi])
  have recent : a < t + Nineteen.lookback j.s := d.last.2.1
  rw [show (Nineteen.lookback j.s:Time) = 2*halfRead j.s by
    unfold Nineteen.lookback halfRead Level.high;push_cast;ring] at recent
  rify at bound recent endAt H hi far
  linarith only [bound,recent,endAt,H,hi,far]

end
end Gacs.Paper.Frontier.Cradle.Glass.Soundings
