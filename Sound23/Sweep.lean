module

public import Inlet23.Result
public import Wait.Done
public import Basin23.Tandem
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

def NoPair (j : MachineStage g) : Prop :=
  ∀ (p : j.Pending) {w v u z} (q : j.RecoveryWindow),
    p.Record p.v w v → 3*j.s.high ≤ w →
    j.protectedBand p.y p.a (leadIn j.s w) p.v → ¬p.roomAt w →
    p.Successive u z w → WorkBand.Loading.scar p u w →
    q.y=p.y → q.a=p.a → q.u=u → q.v=w → Shelter.Launched q → False

theorem onceAt (init : j.startBirth) (nop : NoPair j)
    (k : j.Task)
    (kv : U < k.v) (guard : Harbor.nearGuard j r.o k.a)
    (live : j.U.L.present (decoded j.r j.h r.o U))
    (same : ∀ t ∈ Set.Icc k.u U, decoded j.r j.h r.o t = decoded j.r j.h r.o U)
    (c : Time) (stamp : captures j.r j.h r.o c) (seen : c ≤ U) :
    c ≤ k.u+20000000000000*halfRead j.s := by
  by_contra! far
  have H := Span.wide j
  have hi := Damage.positive j.s
  have before : k.u+3*j.s.high ≤ c := by
    rify at far H hi ⊢;linarith only [far,H,hi]
  have start : k.a ≤ k.u := (Twenty.first j.r j.h k.event).1
  have occupied : j.U.L.present (decoded j.r j.h r.o (k.u+3*j.s.high)) :=
    (congrArg j.U.L.present (same _ ⟨le_self_add,before.trans seen⟩)).mpr live
  have stop : c+3*j.s.high ≤ k.a+3*j.s.next.high := by
    have bound : c ≤ k.a+2*j.s.next.high := ((seen.trans kv.le).trans k.event.2.2.2)
    have fee := Stage.passage_room j.s (Assembly.receiver.room g)
    rify at fee H hi bound ⊢
    linarith only [bound,fee,H,hi]
  obtain ⟨m,near,whole⟩ := guard
  let P : j.Pending :=
    ⟨m,r.o,k.a,k.u+3*j.s.high,c,
      ⟨whole,near, add_le_add_left start _,stop,occupied⟩,
      before,fun t l u => (same t ⟨le_self_add.trans l,u.trans seen⟩).trans
        (same _ ⟨le_self_add,before.trans seen⟩).symm⟩
  obtain ⟨w,v,d⟩ := P.recalled P.order le_rfl
  have wc : w = c := le_antisymm d.order (le_of_not_gt fun h => d.no_new h le_rfl stamp)
  subst w
  have room := Assembly.receiver.room g
  have late : ¬P.roomAt c := by
    intro early
    change c+62000000*j.s.high ≤ k.u+3*j.s.high+(bridgeLimit j.s:Time)*j.s.high at early
    rw [show (bridgeLimit j.s:Time)*j.s.high=10000000000000*halfRead j.s by
      unfold bridgeLimit halfRead; push_cast; ring] at early
    rify at early H hi far;linarith only [early,H,hi,far]
  obtain ⟨u₀,z₀,s⟩ := d.successive room init late
  have big := room_of_width j.s room
  have through := d.guard_at (by
    change k.u+3*j.s.high+3*j.s.high+(Nineteen.lookback j.s:Time) ≤ c
    rw [show (Nineteen.lookback j.s:Time)=2*halfRead j.s by unfold Nineteen.lookback halfRead Level.high;push_cast;ring]
    rify at far H hi ⊢; linarith only [far,H,hi])
  have cost := d.start_at room le_rfl through init
  by_cases clear : j.clearBand P.y (leadIn j.s u₀) c
  · obtain ⟨t,_,go,miss⟩ := repeatedInput (Ribbon.receiver305 g) j P (Stage.paid room j) room s clear d.order
    have path : Stretch j P.y (seedAt j.s u₀) t (j.s.Q/2) :=
      ⟨(P.body (Stage.paid room j) go.1.2).localize,room_of_width _ room,(Caller.early P s s.initial).opening,
        Caller.firstTime P s go,go.2.2⟩
    have here : u₀ ∈ Set.Icc (seedAt j.s u₀) t :=
      ⟨le_self_add.trans (seed_date s.initial).le,go.1.1⟩
    exact miss ⟨_,congrArg (fun x : j.U.S => x.2.1)
      (machineHome (Ribbon.receiver305 g) j path here s.repeated.old.1.1 s.repeated.active),actualFeeds (Ribbon.receiver305 g) j path⟩
  obtain ⟨q,y,a,b,z,ready⟩ := Shelter.repeated P big d late s
  exact nop P q d cost through late s (Loading.located P s.guard d.order clear) y a b z
    (Shelter.launched q big (ready (GTargets.Any23.every_window g j init q)))
#print axioms onceAt

end
end Gacs.Paper.Frontier.Cradle.Glass.Soundings
namespace Gacs.Paper.Frontier.Cradle.Glass.Soundings
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Pending WorkBand.Cycle WorkBand.Cycle.Shelter
variable {g : Goal} {j : MachineStage g}

theorem fromTags (init : j.startBirth) : NoPair j := by
  intro p w v u z q d cost band late pair hit place date first last launched
  have no : ¬Thrust.Reprinted g j p u w := by
    rintro ⟨x,source,mark⟩
    exact Caller.failedSource (Ribbon.receiver305 g) j p pair.repeated mark source
  exact Thrust.no_repeat_tags init
    (e:=p) (u:=u) (z:=z) (w:=w) (v:=v) (q:=q)
    ⟨d,cost,band,late,pair,hit,place,date,first,last,launched,no⟩ d.order
    (fun s => Duet.Any.tags_stay s)
#print axioms fromTags

#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.wait_closed
end Gacs.Paper.Frontier.Cradle.Glass.Soundings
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

theorem recentLatest (old : recentRead a) :
    ∃ c, captures j.r j.h a.o c ∧ 3*j.s.high ≤ c ∧ c ≤ a.T ∧ c < a.z+21*j.s.high ∧
      a.z ≤ c+j.s.next.high+603*halfRead j.s ∧
      ∀ t, t ≤ a.T → captures j.r j.h a.o t → t ≤ c := by
  obtain ⟨d,stamp,paid,dt,lo⟩ := old
  let F := (Finset.Iic ⌊a.T⌋₊).filter (fun n : ℕ => captures j.r j.h a.o n)
  have listed {n : ℕ} : n ∈ F ↔ (n : Time) ≤ a.T ∧ captures j.r j.h a.o n := by
    rw [Finset.mem_filter,Finset.mem_Iic,Nat.le_floor_iff (by exact zero_le)]
  obtain ⟨n,rfl⟩ := grid_candidate _ _ _ j.gridline stamp.1
  have on := listed.mpr ⟨dt,stamp⟩
  have nonempty : F.Nonempty := ⟨n,on⟩
  let c : Time := F.max' nonempty
  obtain ⟨byT,cap⟩ := listed.mp (Finset.max'_mem F nonempty)
  have nc : (n:Time) ≤ c := Nat.cast_le.mpr (Finset.le_max' _ _ on)
  refine ⟨c,cap,paid.trans nc,byT,a.recentCap cap byT,
    lo.trans ((add_le_add nc (le_trans (by
      have b := Stage.passage_room j.s (Assembly.receiver.room g)
      have wide : 10000000000000000000000000000000000000*halfRead j.s ≤ j.s.next.high := by
        exact le_trans (mul_le_mul_of_nonneg_right (by norm_num) (by exact zero_le)) b
      exact wide) le_rfl)).trans le_self_add),?_⟩
  intro t past live
  obtain ⟨m,rfl⟩ := grid_candidate _ _ _ j.gridline live.1
  exact Nat.cast_le.mpr (Finset.le_max' _ _ (listed.mpr ⟨past,live⟩))

theorem recentInitial (init : j.startBirth) (old : recentRead a) :
    ∃ p : Slot a init, p.p.a=p.p.u ∧ Harbor.nearGuard j p.p.y p.p.a ∧
      p.p.u ≤ a.T ∧ ∀ t, t ≤ a.T → captures j.r j.h a.o t → t ≤ p.p.u := by
  obtain ⟨c,stamp,cost,byT,first,soon,latest⟩ := recentLatest old
  obtain ⟨p,home,atC,base,_,span,wide,⟨s⟩⟩ :=
    compactCycle (e:=e) init a.near a.reachAt a.hit a.start a.stop cost stamp first.le soon
  have paid : captures j.r j.h p.y p.u := by rw [home,atC];exact stamp
  have bound : p.v ≤ p.u+2*j.s.next.high := by rw [atC];exact span
  have guard : Harbor.nearGuard j p.y p.a := by rw [home];exact wide
  obtain ⟨skip,service⟩ := firstPair init paid bound s
  obtain ⟨r,ok⟩ := exists_ne skip
  obtain ⟨f,fit,center⟩ := service r ok
  let pick : Slot a init := ⟨p,s,home,paid,atC.le.trans first.le,
    soon.trans (add_le_add_left (add_le_add_left atC.ge _) _),bound,r,f,fit,center,
    .inl ⟨base,guard⟩⟩
  exact ⟨pick,base,guard,atC.le.trans byT,fun t h cap => (latest t h cap).trans atC.ge⟩
theorem summitVast (p : Slot a init) :
    p.p.u + 100000000000000000000000000000000000000 * halfRead j.s ≤ p.s.summit := by
  by_contra! fast
  have pre := p.s.above
  have H := stockWidth j
  have R := Thrust.large j
  have lo : (stateRow j.r j.h p.p.y p.p.u p.s.pivot).age.val + 4223 ≤ j.s.Q := pre.start
  have hi := pre.summit
  unfold Stage.beforeEnd at hi
  have span : p.s.summit ≤ p.p.u + ((100000000000000000000000000000000000000 * j.s.Q : ℕ) : Time) * j.s.high := by
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
    exact fast.le
  have cost := j.body_drift (n:=100000000000000000000000000000000000000*j.s.Q) pre.life span
    (fun u h => (pre.measured u h).2.1)
  change (stateRow j.r j.h p.p.y p.s.summit p.s.pivot).age.val ≤
    (stateRow j.r j.h p.p.y p.p.u p.s.pivot).age.val+2*(100000000000000000000000000000000000000*j.s.Q)+2 at cost
  omega

local notation "runner" => GTargets.relight_bound

/-- If the signal must cross a real task, its canonical output is the one
tested at this task's own summit. Its start need not be the first capture. -/
theorem nearSwitch (nop : NoPair j) (stamp0 : captures j.r j.h a.o c) (past : c ≤ U) (low : a.z ≤ c+10000000000000000000000000000000000000*halfRead j.s) (good : ∀ p : Slot a init, ¬Mismatch a p)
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
  have pay := onceAt (r:=a) init nop k later guard live same c stamp0 past
  have atTop : a.z+2000*halfRead j.s ≤ p.s.summit := by
    refine le_trans ?_ (summitVast p)
    change a.z+2000*halfRead j.s ≤ k.u+100000000000000000000000000000000000000*halfRead j.s
    rify at low pay ⊢
    linarith only [low,pay,show (0:ℝ) ≤ (halfRead j.s:ℝ) from by positivity]
  have bid := (p.pricedAnswer atTop (good p)).2.2 _ out
  exact ⟨bid.1,fun _ => bid⟩

theorem landfall (clock : Twenty.Clock j.r j.h j.c j.M)
    (finish : installed j init) (old : recentRead a) (nop : NoPair j) :
    Newborn.originAt j e ∨ ∃ p : Slot a init, Mismatch a p := by
  by_cases m : ∃ p : Slot a init, Mismatch a p
  · exact .inr m
  have good : ∀ p : Slot a init, ¬Mismatch a p := fun p bad => m ⟨p,bad⟩
  left
  obtain ⟨p,base,wide,byT,last⟩ := recentInitial init old
  obtain ⟨d,sd,_,byD,start⟩ := old
  have low := start.trans (add_le_add_left (last d byD sd) _)
  have high : a.z+2000*halfRead j.s ≤ p.s.summit := by
    refine le_trans ?_ (summitVast p)
    rify at low ⊢
    linarith only [low,show (0:ℝ) ≤ (halfRead j.s:ℝ) from by positivity]
  obtain ⟨after,word,_⟩ := p.pricedAnswer high (good p)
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
    (nearSwitch nop stamp first low good finish right afterHit charge bid.1)
  rw [a.side] at live
  exact .inl ⟨(!a.d,w),ok,live⟩

#print axioms landfall

theorem paid_landfall (clock : Twenty.Clock j.r j.h j.c j.M)
    (finish : installed j init) (old : recentRead a) :
    Newborn.originAt j e ∨ ∃ p : Slot a init, Mismatch a p :=
  landfall clock finish old (fromTags init)
#print axioms paid_landfall

end
end Gacs.Paper.Frontier.Cradle.Glass.Soundings
