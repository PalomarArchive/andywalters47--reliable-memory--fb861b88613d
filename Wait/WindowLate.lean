module

public import Wait.Window
public import Gacs.Paper.Frontier.DuetLetters

/-! CLAUDE_1, 22 December 2026. Generalized from the lab's files named above each section, with
the task's completed window replaced by any recovery window and its first capture as an input. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any
noncomputable section

/-! ShelterDeck · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Record -/
section
namespace Record
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading Loading.Adj
set_option maxRecDepth 3800
set_option maxHeartbeats 1600000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}
open Caller.Field Live.Parity.Height Live.Recover
variable (p : Record e r)
theorem complete : Serving.Bounded j e.y p.a p.b p.dates
    (WorkBand.threshold j.s r) (resetAge j.s r) := by
  constructor
  intro i on n low high
  have small := (p.beforeInit i on).trans_le low
  have site : p.i < j.s.Q := Nat.lt_of_succ_lt p.core.inner.2
  have dist : heightAt j e.y p.i p.b ≤ heightAt j e.y i p.b + j.s.Q :=
    pitch_distance (s:=j.s) (n:=j.s.Q)
      (p.run.passage.strip.rows p.b ⟨p.within.2.1.le,le_rfl⟩).2.1 on p.i site (by omega) (by omega)
  rw [p.late] at dist
  have late : n < heightAt j e.y i p.b := by
    unfold endRound at dist
    unfold resetAge Eval.unit at high
    have := (stages j.s).1
    omega
  have spot := p.cutAt on small late
  exact ⟨spot.date,spot.atAge,spot.rose⟩

end Record
end

/-! ShelterPanel · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Record -/
section
namespace Record
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading Loading.Adj
set_option maxRecDepth 3800
set_option maxHeartbeats 1600000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}
open Caller.Field Live.Parity.Height Live.Recover
variable (p : Record e r) (z : Ten.Input j.U.S)
def before (y : Fin 3) :=
  Ribbon.readBand ((Ribbon.receiver305 g).headerWidth j.n) (sourceRail y)
    (Serving.snap j e.y p.dates (jobBegin j.s r y))

end Record
end

/-! DuetLaunch · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Duet -/
section
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}
open Legal Live.Parity
theorem firstRecord (s : Six.Schedule e)
    (zero : ¬risk e (s.ca 0) (s.cb 0)) :
    ∃ z : Record e 0, fitsSix e s 0 z := by
  have room : 400000000 ≤ j.s.plan.R :=
    (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
  have band := s.compute 0
  obtain ⟨strip,_,clear⟩ := Gate.sound s.above room band.left band.right band.order zero
  obtain ⟨passage,edge⟩ := Interval.launch (o:=e.y) room s.above.core
    band.left.age band.right.age band.order strip
  obtain ⟨p,cut⟩ := Interval.intervalPass (o:=e.y) passage edge
  exact ⟨⟨⟨s.pivot,s.above.core,s.ca 0,s.cb 0,
    ⟨band.left.lo.le,band.order,band.right.hi.le.trans s.above.date.2⟩,
    band.left.age,band.right.age,p,cut,clear⟩⟩,rfl,rfl,rfl,zero⟩

def ready (z : Record e 0) (i : ℕ) :=
  z.dates i (Warp.ready (localVisit j.s 0))

theorem reserve (z : Record e 0) :
    Serving.Deck j e.y z.a z.b z.i (enter j.s) ∧
    Serving.Bounded j e.y z.a z.b z.dates (enter j.s) (Warp.ready (localVisit j.s 0)) := by
  have h : WorkBand.threshold j.s 0 = enter j.s := by
    simp [WorkBand.threshold,Wave.origin,enter]
  refine ⟨h ▸ z.deck,⟨?_⟩⟩
  intro x on n l r
  exact z.complete.cut x on _ (h.le.trans l) (r.trans (Legal.dates j.s 0 z.deck.room).2.2.1.le)

theorem beginAt (z : Record e 0) (site : i < j.s.Q) :
    ready z i ∈ Set.Icc z.a z.b ∧ j.pinTime z.a Twelve.reach ≤ ready z i ∧
    heightAt j e.y i (ready z i) = Warp.ready (localVisit j.s 0) := by
  obtain ⟨deck,pass⟩ := reserve z
  have dates := Legal.dates j.s 0 deck.room
  have small : enter j.s ≤ Warp.ready (localVisit j.s 0) :=
    (show enter j.s ≤ cycleAt j.s 0 + (localVisit j.s 0).legalPeriod by
      unfold cycleAt;omega).trans dates.2.1
  obtain ⟨atTime,clock,_⟩ := pass.cut i site _ small le_rfl
  refine ⟨atTime,?_,clock⟩
  have warm := deck.heated site atTime.1 atTime.2 (small.trans_eq clock.symm)
  refine le_trans ?_ warm.le
  rw [Stage.pin_cost]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

end

/-! DuetFrom · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Duet -/
section
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}
open Legal Live.Parity
variable {s : Six.Schedule e} {z : Record e 0} {p : Record e r}
theorem fromZero (first : fitsSix e s 0 z) (next : fitsSix e s r p)
    (y : Fin 3) (site : i < j.s.Q) : ready z i ≤ p.dates i (jobBegin j.s r y) := by
  obtain ⟨_,za,zb,_⟩ := first
  obtain ⟨_,pa,pb,_⟩ := next
  obtain ⟨date,_,low,_⟩ := reading p y site
  have u := (beginAt z site).1
  by_cases h : r = 0
  · subst r
    have A : z.a = p.a := za.trans pa.symm
    have B : z.b = p.b := zb.trans pb.symm
    have lim : jobBegin j.s 0 y ≤ resetAge j.s 0 := by
      have right : jobEnd j.s 0 y ≤ sendAge j.s 0 :=
        (jobDates (Ribbon.receiver305 g) j z.deck.room 0 y).2.1
      unfold jobEnd sendAge Desk.begin at right
      unfold resetAge
      have := (interval j.s 0 z.deck.room).2.2.2
      omega
    have left : WorkBand.threshold j.s 0 ≤ Warp.ready (localVisit j.s 0) := by
      simp only [WorkBand.threshold,Wave.origin,Fin.val_zero,zero_mul,add_zero,Warp.ready,localVisit]
      omega
    have cmp := Serving.ordered z.deck z.complete site left lim
      (Legal.beforeReader j.s 0 y z.deck.room)
    unfold ready
    unfold Record.dates at cmp ⊢
    rw [A,B] at cmp ⊢
    exact cmp
  have wide := gap j.s z.core.size z.deck.room (show (0:Fin 3) < r by omega)
  have step := (s.compute 0).right.ordered (s.compute r).left (by omega)
  rw [zb] at u
  rw [pa] at date
  exact u.2.trans (step.le.trans date.1)

theorem runway (first : fitsSix e s 0 z) : z.a + 2*j.s.high ≤ z.b := by
  rw [first.2.1,first.2.2.1]
  have wide : beginRound j.s 0 + 124000002 < endRound j.s 0 := by
    have part := (interval j.s 0 z.deck.room).2.2.2
    have large := z.core.size
    unfold beginRound endRound Eval.unit
    unfold Eval.unit at part
    omega
  have span := Gate.distant s.above (s.compute 0).left (s.compute 0).right wide
  exact (add_le_add_right (mul_le_mul_of_nonneg_right
    (by norm_num : (2:Time) ≤ 62000000) zero_le) _).trans span.le

end

/-! DuetIntact · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Duet -/
section
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}
open Legal Live.Parity
variable {s : Six.Schedule e} {z : Record e 0} {p : Record e r}
/-- For a surviving pitch, compare the physical symbol at the end
of the votes to the symbol at any later selected job. -/
theorem intact (first : fitsSix e s 0 z) (next : fitsSix e s r p)
    (run : Curtain.carries e i z.a s.summit)
    (site : i < j.s.Q) (y : Fin 3) (lane : Bool) :
    Serving.snap j e.y p.dates (jobBegin j.s r y) i (Slot.box (sourceRail y) lane) =
    Serving.snap j e.y z.dates (Warp.ready (localVisit j.s 0)) i (Slot.box (sourceRail y) lane) := by
  obtain ⟨start,hot,early⟩ := beginAt z site
  have hold := fromZero first next y site
  obtain ⟨date,_,_,last⟩ := reading p y site
  have late : p.b < s.summit := next.2.2.1.trans_lt (s.compute r).right.hi
  have inside : Pulse.own (Slot.box (sourceRail y) lane) :=
    Or.inl (Legal.railLow (sourceFit y) lane)
  simp only [Serving.snap,ite_eq_left inside]
  have full : members j.r j.h e.y z.a :=
    z.deck.strip.rows z.a ⟨le_rfl,z.within.2.1.le⟩
  have before := date.2.trans late.le
  refine retained y lane hold site (run.1.during start.1 hold before) ?_
  intro t atT
  have pos := Curtain.atPitch (Gap15.affordable z.deck.room) run full site
    ⟨start.1.trans atT.1,atT.2.trans before⟩
  have bottom := Curtain.clock run hot atT.1 (atT.2.trans before)
  have top := Curtain.clock run (hot.trans atT.1) atT.2 before
  exact ⟨early.ge.trans bottom,lt_of_le_of_lt (Nat.add_le_add_right top _) last,pos⟩

end

/-! DuetTransport · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Duet -/
section
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}
open Legal Live.Parity
variable {s : Six.Schedule e} {z : Record e 0} {p : Record e r}
theorem transport (first : fitsSix e s 0 z) (next : fitsSix e s r p)
    (y : Fin 3) : p.before y =
    Ribbon.readBand ((Ribbon.receiver305 g).headerWidth j.n) (sourceRail y)
      (Serving.snap j e.y z.dates (enter j.s)) := by
  let A := Ribbon.receiver305 g
  obtain ⟨deck,obs⟩ := reserve z
  have previous := corrected g e.y deck obs y
  dsimp only at previous
  refine (Ribbon.idempotent (s:=j.s) A.scale (A.headerWidth j.n) _ ?_).1
  erw [← previous]
  apply burst_apart (β:=2) (t:=2)
  obtain ⟨scar,keep⟩ := Curtain.run (j:=j) (e:=e) A.scale A.margins.smallGap A.width s.above
  refine ⟨scar,?_⟩
  intro b neq
  by_contra bad
  have away : Twenty.outside scar b.val := fun n w => bad ⟨n,w⟩
  apply neq
  funext d
  let w := RS.width (degree j.s A.degree)
  have span : w = 54*j.s.P := Height.width j.s A.scale
  have fits : d.val < 54*j.s.P := d.isLt.trans_eq span
  have top : b.val < Height.checks j.s + 8 := b.isLt
  have through : z.b < s.summit := first.2.2.1.trans_lt (s.compute 0).right.hi
  have dry : ¬risk e z.a z.b := by
    rw [first.2.1,first.2.2.1]
    exact first.2.2.2
  have run := keep b.val away top d.val fits z.a z.b z.within.1 (runway first) through dry
  have small : 54*j.s.P*b.val + d.val < j.s.Q := by
    have bound := Nat.mul_le_mul_right (54*j.s.P) top
    rw [Nat.succ_mul,Nat.mul_comm b.val] at bound
    exact (Nat.add_lt_add_left fits _).trans_le (bound.trans (Height.header j.s A.scale))
  dsimp only [Ribbon.wordAt]
  rw [show RS.width (degree j.s A.degree) * b.val = 54*j.s.P*b.val from congrArg (· * b.val) span]
  split
  · exact intact first next run small y false
  exact intact first next run small y true

end

/-! DuetPastGoal · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Duet -/
section
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}
open Legal Live.Parity
/-- The home rail seen at any dry launch is the one at entry to
Legalize whenever the first Compute record was dry. -/
def FirstHomeGoal : Prop :=
  ∀ (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    (s : Six.Schedule e) {r : Fin 3}
    (z : Record e 0) (p : Record e r), fitsSix e s 0 z → fitsSix e s r p →
    p.home = Ribbon.readBand ((Ribbon.receiver305 g).headerWidth j.n) Slot.util
      (Serving.snap j e.y z.dates (enter j.s))

end

/-! DuetPast · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Duet -/
section
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}
open Legal Live.Parity
/-- Use the physical sparse comparison before and after one strike. -/
theorem firstHome : FirstHomeGoal := by
  intro g j e s r z p first next
  exact transport first next 1

end

/-! DuetArrivalGoal · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Duet -/
section
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}
open Legal Live.Parity
/-- A direct hit before capture cannot obstruct initial Compute.
No assumption about the preceding work period. -/
def NotEarly (e : j.RecoveryWindow) (s : Six.Schedule e) :=
  ∀ w, e.impact w → s.cb 0 + 3*j.s.high < w

def HomeWithoutEarly : Prop :=
  ∀ (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    (s : Six.Schedule e) {r : Fin 3} (p : Record e r),
    captures j.r j.h e.y e.u → fitsSix e s r p → NotEarly e s →
    p.home = Nineteen.letter j.r.tracks (Nineteen.block j.s j.L j.h e.y e.u)

def DryFirst : Prop :=
  ∀ (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    (s : Six.Schedule e), NotEarly e s →
    ¬risk e (s.ca 0) (s.cb 0)

/-- Before a later strike the physical strip begins at capture.
No final-age assumption is used. -/
def EarlyGoal : Prop :=
  ∀ (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    (s : Six.Schedule e)
    (z : Record e 0), fitsSix e s 0 z →
    captures j.r j.h e.y e.u → NotEarly e s →
    j.RimStrip e.y e.u z.b s.pivot ∧ e.u+j.s.high ≤ z.b

/-- If the island is later than the first pass, every selected
Compute run reads precisely the captured home letter. -/
def ArrivalGoal : Prop :=
  ∀ (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    (s : Six.Schedule e) {r : Fin 3}
    (z : Record e 0) (p : Record e r), captures j.r j.h e.y e.u → fitsSix e s 0 z → fitsSix e s r p →
    NotEarly e s →
    p.home = Nineteen.letter j.r.tracks (Nineteen.block j.s j.L j.h e.y e.u)

end

/-! DuetDry · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Duet -/
section
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}
open Legal Live.Parity
/-- A direct hit before capture is too old to make this first
round unsafe. The protected pitch must first traverse the opening ages. -/
theorem dryFirst : DryFirst := by
  intro g j e s later
  rintro ⟨w,hit,upper,lower⟩
  have old : w ≤ e.u := le_of_not_gt fun h => (later w ⟨h,hit⟩).not_ge upper
  let band := (s.compute 0).left
  have close : s.ca 0 ≤ e.u+60000000*j.s.high := lower.trans (add_le_add_left old _)
  have drift := j.body_drift (n:=60000000)
    (s.above.life.during le_rfl band.lo.le band.hi.le)
    (by rw [Nat.cast_ofNat]; exact close)
    (fun u l => (s.above.measured u ⟨l.1,l.2.trans band.hi.le⟩).2.1)
  change heightAt j e.y s.pivot (s.ca 0) ≤ heightAt j e.y s.pivot e.u + 2*60000000+2 at drift
  have start : heightAt j e.y s.pivot e.u + 4223 ≤ j.s.Q := s.above.start
  have room : 400000000 ≤ j.s.plan.R :=
    (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
  have gate : heightAt j e.y s.pivot (s.ca 0) = beginRound j.s 0 := band.age
  have := (roundRange j.s 0 room).1
  have size := (stages j.s).1
  have mass := compute j.s room
  omega

end

/-! DuetEarly · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Duet -/
section
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}
open Legal Live.Parity
variable {D : Design} {δ : ℝ} {j : Stage D δ} {e : j.RecoveryWindow}
    {i : ℕ} {t a b : Time}
theorem fromOpening (z : Ascent e i t) (room : 400000000 ≤ j.s.plan.R)
    {n : ℕ} (early : e.u ≤ a) (y : Gate e i t n b) (_order : a < b)
    (cap : captures j.r j.h e.y e.u)
    (dry : ∀ w, e.impact w → b+3*j.s.high < w) :
    j.RimStrip e.y a b i := by
  have late := y.hi.le.trans z.date.2
  have none (w : Time) (low : a < w+4*j.s.high) (high : w ≤ b+3*j.s.high)
      (hit : smudge j.s j.L j.h e.y e.a w) : False :=
    (dry w (e.recent_hit cap (early.trans le_self_add) low hit)).not_ge high
  have full (u : Time) (d : u ∈ Set.Icc a b) : members j.r j.h e.y u := by
    by_contra bad
    obtain ⟨w,h,upper,lower⟩ := (z.measured u
      ⟨early.trans d.1,d.2.trans y.hi.le⟩).2.2 bad
    exact (dry w h).not_ge (upper.trans (add_le_add_left d.2 _))
  have data := e.watch_clear (a:=a) (b:=b) (early.trans le_self_add) late none
  have rim : j.rimClear e.y a b := by
    rintro y ⟨k,on,near⟩ v lo hi
    apply Fourteen.cover
    rintro w low high ⟨z,side,bad⟩
    change v < w+4*j.s.high at low
    change w ≤ v+3*j.s.high at high
    have edge : 25*|y-Nineteen.place j.s e.y k| ≤ (j.s.next.B:ℤ) := by
      rw [(limits j.s).1,Nat.cast_mul]
      have size : (25:ℤ) ≤ j.s.Q := by have := (stages j.s).1;omega
      exact mul_le_mul (by omega) near (abs_nonneg _) (by omega)
    have close : |z-y| ≤ 5*(j.s.B:ℤ) := by
      rw [Ten.in_I] at side
      simp only [ite_true,show j.M.B = j.s.B from rfl] at side
      rw [abs_eq_max_neg]
      omega
    have lower := (le_self_add.trans lo.le).trans_lt low
    have upper := high.trans (add_le_add_left hi _)
    exact none w lower upper ⟨z,test_band on edge close,⟨e.early w
      ((early.trans_lt lower).trans_le (by gcongr;norm_num)),
      upper.trans ((add_le_add_left late _).trans e.stop)⟩,bad⟩
  exact ⟨Gap15.affordable room,z.core.inner,rim,data,fun u d _ => full u d,
      fun u d => (z.young u ⟨early.trans d.1,d.2.trans y.hi⟩).below⟩

/-- Recovery's cost estimate forces every earlier row to be full
when the first hit is after the pass. -/
theorem earlyStrip : EarlyGoal := by
  intro g j e s z first cap later
  have hi : s.ca 0 < s.cb 0 := (s.compute 0).order
  refine ⟨?_,?_⟩
  · rw [first.2.2.1]
    refine fromOpening s.above z.deck.room le_rfl (s.compute 0).right
      ((s.compute 0).left.lo.trans hi) ?_ later
    exact cap
  exact (add_le_add z.within.1 (show j.s.high ≤ 2*j.s.high by
    rw [two_mul];exact le_self_add)).trans (runway first)

end

/-! DuetArrival · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Duet -/
section
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}
open Legal Live.Parity
/-- The initial snap reads precisely the utility at capture when
there is no new hit until after the first Compute, independent of the prior period. -/
theorem arrival : ArrivalGoal := by
  intro g j e s r z p cap first next later
  let A := Ribbon.receiver305 g
  obtain ⟨strip,time⟩ := earlyStrip g s z first cap later
  obtain ⟨deck,pass⟩ := reserve z
  have small : enter j.s ≤ Warp.ready (localVisit j.s 0) :=
    (show enter j.s ≤ cycleAt j.s 0 + (localVisit j.s 0).legalPeriod by
      unfold cycleAt;omega).trans (Legal.dates j.s 0 deck.room).2.1
  rw [firstHome g s z p first next]
  let old := scanAt A j e.y e.u
  refine Eq.trans (b:=Ribbon.readBand (A.headerWidth j.n) Slot.util old) ?_
    (Ribbon.installedReads (p:=A.frame) (n:=j.n) A.scale (A.headerWidth j.n)
      (block j.s j.L j.h e.y e.u))
  apply Ribbon.shifted
  apply Post.packed (s:=j.s) (t:=Slot.util) (u:=Slot.util) A.scale
  intro i lane hit
  have on := Post.fits A.scale hit
  have own : Live.Parity.Pulse.own (Slot.box Slot.util lane) := railOwned 1 lane
  rw [Serving.snap,ite_eq_left own]
  obtain ⟨date,_,_⟩ := pass.cut i on _ le_rfl small
  have low := z.within.1.trans date.1
  have life := Ballot.column strip on time
  refine Eq.trans (arrivalBit lane low on (life.during le_rfl low date.2) ?_)
    (Caller.link A.frame j.n (block j.s j.L j.h e.y e.u) i on _).symm
  intro t bounds
  have dt := bounds.2.le.trans date.2
  have row := strip.rows t ⟨bounds.1,dt⟩
  refine ⟨?_,Serving.pitch A j row on⟩
  by_contra! high
  by_cases prev : z.a ≤ t
  · exact bounds.2.not_ge (Serving.beforeAt deck pass on le_rfl small ⟨prev,dt⟩ high)
  have room := z.deck.room
  have lt := lt_of_not_ge prev
  have warm : EarlyStrip.margin j e.u < t := by
    by_contra! cold
    have drift : heightAt j e.y i t ≤ heightAt j e.y i e.u + 2*2820+2 :=
      j.body_drift (n:=2820) (life.during le_rfl bounds.1 dt) (by rw [Nat.cast_ofNat];exact cold)
        (fun w d => Ballot.notCut strip on time w ⟨d.1,d.2.trans dt⟩)
    have inside : s.pivot < j.s.Q := Nat.lt_of_succ_lt s.above.core.inner.2
    have dist := pitch_distance (s:=j.s) (n:=j.s.Q)
      (strip.rows e.u ⟨le_rfl,le_self_add.trans time⟩).2.1 inside i on (by omega) (by omega)
    have smallAge : heightAt j e.y s.pivot e.u + 4223 ≤ j.s.Q := s.above.start
    have ⟨size,_⟩ := stages j.s
    have := compute j.s room
    change (stateRow j.r j.h e.y e.u s.pivot).age.val + 4223 ≤ j.s.Q at smallAge
    change heightAt j e.y i t ≤ (stateRow j.r j.h e.y e.u i).age.val + _ + _ at drift
    unfold enter at high
    omega
  have oldAge : heightAt j e.y i t ≤ heightAt j e.y i z.a :=
    strip.monotone on warm.le lt.le z.within.2.1.le
  have := deck.small on
  omega

/-- Only a strike in the opening part of this work period can
still require reconstructing the home word from a former writer. -/
theorem homeWithoutEarly : HomeWithoutEarly := by
  intro g j e s r p cap keep later
  obtain ⟨z,first⟩ := firstRecord s (dryFirst g s later)
  exact arrival g s z p cap first keep later

end

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any

#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any.homeWithoutEarly
