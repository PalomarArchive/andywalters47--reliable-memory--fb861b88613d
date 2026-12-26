module

public import Sound23.Sweep
public import Basin23.Seed

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Soundings
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Seventeen.Locus Stage.Pending WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4800
set_option maxHeartbeats 2800000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New}
  {init : j.startBirth} {a : Row j e} {c w U : Time}

open Harbor


local notation "runner" => GTargets.relight_bound
theorem paidSwitch (h : ∀ p : Slot a init, a.z ≤ p.s.summit + 1100000000000000000000000000*halfRead j.s → a.z+2000*halfRead j.s ≤ p.s.summit) (good : ∀ p : Slot a init, ¬Mismatch a p)
    (finish : installed j init) (right : U ≤ a.T) (left : a.z ≤ U)
    (charge : Charge j e a.o U a.x a.z)
    (live : j.U.L.present (decoded j.r j.h a.o U)) :
    onNext j e a.o (!a.d) U := by
  intro k loc early later stop guard same
  have byT := early.trans right
  have cap := Loading.Post.firstCut (Ribbon.receiver305 g) j k (Assembly.receiver.room g) init
  have stamp : captures j.r j.h a.o k.u := by rw [←loc];exact cap
  have cost := charge.timely live early (fun t l r => same t ⟨l,r⟩)
  have mx : k.u ≤ a.z+21*j.s.high := (a.recentCap stamp byT).le
  have soon : a.z ≤ k.u+j.s.next.high+603*halfRead j.s :=
    left.trans (cost.trans le_self_add)
  have start : k.a ≤ k.u := (Twenty.first j.r j.h k.event).1
  have bound := k.event.2.2.2.trans (add_le_add_left start _)
  let b := decide (skip k runner init = 1)
  let f := Harbor.chosen k init b
  have eq := chosen_eq k init b
  have center : f.home = Nineteen.letter j.r.tracks (Nineteen.block j.s j.L j.h k.x k.u) := chosen_home k init b
  let p : Slot a init :=
    ⟨(completed k).window,itinerary k runner init,loc,cap,mx,soon,bound,_,f,
      fitsChosen k init b,center,.inr ⟨k,byT,stop,rfl,HEq.rfl,HEq.rfl⟩⟩
  have out : (decoded j.r j.h a.o k.v).2 = j.U.Tr p.f.vote.arg := by
    rw [←loc]
    exact (exactOutput k init finish).trans (congrArg j.U.Tr eq.symm)
  have atTop := h p (switchNear p k rfl later guard left live same)
  have bid := (p.pricedAnswer atTop (good p)).2.2 _ out
  exact ⟨bid.1,fun _ => bid⟩

theorem recentTandem (clock : Twenty.Clock j.r j.h j.c j.M)
    (finish : installed j init) (old : Prior a) (h : ∀ p : Slot a init, a.z ≤ p.s.summit + 1100000000000000000000000000*halfRead j.s → a.z+2000*halfRead j.s ≤ p.s.summit) :
    Newborn.originAt j e ∨ ∃ p : Slot a init, Mismatch a p := by
  by_cases m : ∃ p : Slot a init, Mismatch a p
  · exact .inr m
  have good : ∀ p : Slot a init, ¬Mismatch a p := fun p bad => m ⟨p,bad⟩
  left
  obtain ⟨p,base,wide,byT,last⟩ := initial init old
  obtain ⟨after,word,_⟩ := p.pricedAnswer (h p (summitNear init a old p last)) (good p)
  obtain ⟨funded,upper,floor⟩ := p.prices base wide after
  let U := min a.T p.s.summit
  have right : U ≤ a.T := min_le_left _ _
  have height : U ≤ p.s.summit := min_le_right _ _
  have first : p.p.u ≤ U := le_min byT p.s.above.date.1
  have afterHit : a.z ≤ U := le_min (le_self_add.trans a.offset) (le_self_add.trans after)
  have left : a.T ≤ U+1000000000000000000000000000*halfRead j.s := by
    unfold U
    rcases le_total a.T p.s.summit with h|h
    · rw [min_eq_left h]
      exact le_self_add
    rw [min_eq_right h]
    exact floor
  have charge := Slot.chargeAt (a:=a) init clock left right
  have strip : linkedDates j.r j.h a.o p.p.u U := by
    rw [←p.home]
    exact link p.p p.s p.cap base height p.span
  have stamp : captures j.r j.h a.o p.p.u := by rw [←p.home];exact p.cap
  have bid : signaled j e (!a.d) (decoded j.r j.h a.o U) := by
    apply paidDisplay init a.side stamp first ((le_self_add.trans funded).trans first)
      charge.recent.le (charge.recent.le.trans upper) strip
    intro t period found
    have eq := le_antisymm (last t (period.2.trans right) found) period.1
    rw [eq]
    exact word
  obtain ⟨⟨w,ok⟩,live⟩ := charge.result a.side bid
    (paidSwitch h good finish right afterHit charge bid.1)
  rw [a.side] at live
  exact .inl ⟨(!a.d,w),ok,live⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Soundings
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

theorem oldPeak23 (p : Slot r init) (early : p.s.summit < r.z+2000*halfRead j.s)
    (endAt : a+20*j.s.high = r.z) :
    ∃ M : ℕ, (M:Time) ≤ min a p.s.summit ∧ min a p.s.summit ≤ (M:Time)+j.s.high ∧
      members j.r j.h r.o M ∧
      j.s.U ≤ (stateRow j.r j.h r.o M (j.s.Q/2)).age.val+7000*j.s.Q := by
  let b := min a p.s.summit
  have first : b ≤ a := min_le_left _ _
  have ct : b ≤ p.s.summit := min_le_right _ _
  have H := Span.wide j
  have hi := Damage.positive j.s
  have room := summitRoom p
  have close : p.s.summit ≤ b+3000*halfRead j.s := by
    rcases min_choice a p.s.summit with h|h
    · change b = a at h
      rw [h]
      rify at early endAt H hi ⊢
      linarith only [early,endAt,H,hi]
    · change b = p.s.summit at h
      exact h.ge.trans le_self_add
  let M := ⌊b⌋₊
  have up : (M:Time) ≤ b := Nat.floor_le (by exact zero_le)
  have lower : b ≤ (M:Time)+j.s.high :=
    (Nat.lt_floor_add_one _).le.trans (add_le_add le_rfl (Shoulder.unit j))
  refine ⟨M,up,lower,?_⟩
  have lo : b ≤ (M:Time)+2*j.s.high := lower.trans (add_le_add le_rfl (by rw [two_mul];exact le_self_add))
  have pre := p.s.above
  have dry := cleanBefore p endAt early
  rw [←p.home] at dry ⊢
  have paid := room
  let t : Time := M
  change b ≤ t+2*j.s.high at lo
  have started : p.p.u ≤ t := by
    rify at paid close lo H hi ⊢
    linarith only [paid,close,lo,H,hi]
  have ts := up.trans ct
  have aa : members j.r j.h p.p.y t := by
    by_contra bad
    obtain ⟨s,⟨_,y,zone,_,hit⟩,rb,ur⟩ := (pre.measured t ⟨started,ts⟩).2.2 bad
    have small : j.reach p.p.y y := by
      rw [Ten.in_I] at zone
      simp only [Bool.false_eq_true,ite_false] at zone
      unfold Stage.reach;omega
    apply dry y small s _ (rb.trans (add_le_add_left (up.trans first) _)) hit
    rify at ur lo paid close H hi ⊢
    linarith only [ur,lo,paid,close,H,hi]
  refine ⟨aa,?_⟩
  have Q := stockWidth j
  have ix : j.s.Q/2 < j.s.Q := by omega
  rw [p.home] at aa ⊢
  exact pivotSeed p endAt early first ct close lo up (Sprout.stamped aa.cohort ix)
theorem beforeSea23 (p : Slot r init) (old : Prior r) (no : ¬ recentRead r)
    (endAt : a+20*j.s.high = r.z) (top : p.s.summit < r.z+2000*halfRead j.s)
    {w : Time} (date : w+10000000000000000000000000000*halfRead j.s = r.z) :
    ∀ V ≤ a, Nineteen.cohort j.r j.h r.o V → Thrust.Strip j r.o p.p.u w V := by
  obtain ⟨X,b,owner,early⟩ := old
  obtain ⟨d,c,E,t,dry,pay,ce,eq,_,pre,post,stamp,linked⟩ :=
    Recent.anteStamp init r.near r.reachAt r.hit r.cost r.offset r.signal.1 r.mem owner early
  have zT := le_self_add.trans r.offset
  have tT := (le_self_add.trans pre).trans zT
  have Et : E ≤ t := le_self_add.trans eq.le
  have hi := Damage.positive j.s
  have bp := Thrust.positive j
  have off : (Nineteen.lookback j.s:Time) = 2*halfRead j.s := by
    unfold Nineteen.lookback halfRead Level.high
    push_cast
    ring
  have on : 0 < j.s.Q := by have := stockWidth j; omega
  have bc : b ≤ c := by
    by_contra! cb
    have bE : b ≤ E := by
      rify at eq post early bp ⊢
      linarith only [eq, post, early, bp]
    let q := max c (b-halfRead j.s)
    have cq : c ≤ q := le_max_left _ _
    have qb : q < b := by
      apply max_lt cb
      by_cases vb : halfRead j.s ≤ b
      · have qe := tsub_add_cancel_of_le vb
        rify at qe bp ⊢
        linarith only [qe,bp]
      · rw [tsub_eq_zero_of_le (le_of_not_ge vb)]
        exact lt_of_le_of_lt zero_le cb
    have bq : b ≤ q + halfRead j.s := tsub_le_iff_right.mp (le_max_right _ _)
    obtain ⟨l,_,lq,ql,cand⟩ := linked q ⟨cq,qb.le.trans bE⟩
    rw [off] at ql
    apply owner.1.2 _ _ (lq.trans_lt qb) _ (Sprout.stamped cand.2.2 on)
    rw [mul_assoc]
    change b ≤ l + 600*halfRead j.s
    rify at ql bq bp ⊢
    linarith only [bq,ql,bp]
  have far : c+10000000000000000000000000000000000000*halfRead j.s < r.z := by
    by_contra! near
    exact no ⟨c,stamp,le_add_self.trans pay,ce.le.trans (Et.trans tT),near⟩
  have span := summitVast p
  have hs := Span.wide j
  have base : p.p.u+10*j.s.high+1202*halfRead j.s ≤ w := by
    rify at span hs top date hi ⊢
    linarith only [span,hs,top,date,hi]
  have start : b+1202*halfRead j.s ≤ w := by
    rify at far date bp bc ⊢
    linarith only [far,date,bp,bc]
  have paid := cleanBefore p endAt top
  intro V Va cohortV
  have VT := Va.trans ((le_self_add.trans endAt.le).trans zT)
  have clear : j.clearBand r.o p.p.u V := by
    intro y inside s lo up
    exact paid y inside s lo (up.trans (add_le_add_left Va _))
  refine ⟨init,clear,le_self_add.trans base,?_,cohortV⟩
  intro v range y home mat
  exact Home.noLate r.mem owner clear (m:=15000000*j.s.Q) (by omega)
    (start.trans range.1) (base.trans range.1) range.2 (range.2.trans VT) home mat


open Harbor

structure Landing (p : Slot r init) (b w : Time) (M : ℕ) (a : Time) : Prop where
  boundary : b + 20*j.s.high = r.z
  left : w + 10000000000000000000000000000*halfRead j.s = r.z
  summit : p.s.summit < r.z + 2000*halfRead j.s
  dated : r.z ≤ p.s.summit+1100000000000000000000000000*halfRead j.s
  strips : ∀ V ≤ b, Nineteen.cohort j.r j.h r.o V → Thrust.Strip j r.o p.p.u w V
  earlier : (M:Time) ≤ min b p.s.summit
  nearby : min b p.s.summit ≤ (M:Time)+j.s.high
  row : members j.r j.h r.o M
  old : j.s.U ≤ (stateRow j.r j.h r.o M (j.s.Q/2)).age.val+7000*j.s.Q
  room : w + Thrust.length j.s ≤ a
  less : a+2*Thrust.length j.s ≤ (M:Time)
  more : (M:Time) ≤ a+5*Thrust.length j.s
  start : Thrust.launchRow j r.o a
  active : Thrust.hot j r.o a

theorem landing (clock : Twenty.Clock j.r j.h j.c j.M)
    (finish : installed j init) (old : Prior r) (no : ¬recentRead r)
    (unpaid : ¬Newborn.originAt j e) (same : ∀ p : Slot r init, ¬Mismatch r p) :
    ∃ (p : Slot r init) (b w : Time) (M : ℕ) (a : Time), Landing p b w M a := by
  obtain ⟨p,dated,top⟩ : ∃ p : Slot r init,
      r.z ≤ p.s.summit+1100000000000000000000000000*halfRead j.s ∧
      p.s.summit < r.z+2000*halfRead j.s := by
    by_contra! all
    rcases recentTandem clock finish old all with done|⟨p,bad⟩
    · exact unpaid done
    exact same p bad
  have vast := summitVast p
  have huge : 10000000000000000000000000000*halfRead j.s ≤ r.z := by
    have pos := Thrust.positive j
    have hw := le_add_self.trans vast
    rify at pos hw top ⊢
    linarith only [pos,hw,top]
  have H := Span.wide j
  have hi := Damage.positive j.s
  have cost : 20*j.s.high ≤ r.z := by
    rify at huge H hi ⊢
    linarith only [huge,H,hi]
  obtain ⟨b,hb⟩ := exists_add_of_le cost
  obtain ⟨w,hw⟩ := exists_add_of_le huge
  rw [add_comm] at hb hw
  have strip := beforeSea23 p old no hb.symm top hw.symm
  obtain ⟨M,before,close,row,peak⟩ := oldPeak23 p top hb.symm
  have room : w + 6*Thrust.length j.s ≤ (M:Time) := by
    unfold Thrust.length
    rcases min_choice b p.s.summit with c|c <;> rw [c] at close <;>
      rify at hw hb H hi close dated ⊢ <;> linarith only [hw,hb,H,hi,close,dated]
  have len : 5*Thrust.length j.s ≤ (M:Time) :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num : (5:Time) ≤ 6) zero_le)
      (le_add_self.trans room)
  obtain ⟨s,hs⟩ := exists_add_of_le len
  rw [add_comm] at hs
  have earlier : w+Thrust.length j.s ≤ s := by
    have pos := zero_le (a:=Thrust.length j.s)
    rify at hs room pos ⊢; linarith only [hs,room,pos]
  have fee : s+4*Thrust.length j.s ≤ (M:Time) := hs.ge.trans' (by gcongr;norm_num)
  obtain ⟨a,first,last,launch,active⟩ :=
    (strip M (before.trans (min_le_left _ _)) row.cohort).peak (le_self_add.trans earlier) fee
  have sa := le_self_add.trans first
  refine ⟨p,b,w,M,a,hb.symm,hw.symm,top,dated,strip,before,close,row,peak,
    earlier.trans sa,?_,?_,launch,active⟩
  · rify at last hs ⊢;linarith only [last,hs]
  exact hs.le.trans (add_le_add_left sa _)

#print axioms landing
end
end Gacs.Paper.Frontier.Cradle.Glass.Soundings
