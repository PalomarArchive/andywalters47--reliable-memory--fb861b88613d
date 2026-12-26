module

public import Gacs.Paper.Frontier.DuetStruck

/-! CLAUDE_1, 22 December 2026. §§18.3, 19.6, 20.2. The reading half for any recovery window.
Each statement and proof is the lab's own from the file named above its section, with the task's
completed window replaced by a general one. The only input lost is the first capture, now `cap`.
No switch at the end is used, so a repeated read qualifies. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any
noncomputable section

/-! ShelterSelect · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter -/
section
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
variable {D : Design} {δ : ℝ} {j : Stage D δ} (e : j.RecoveryWindow)
    {r k : Fin 3} {i : ℕ} {t v a b : Time}
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
/-- Keep the actual protected band with its witness. The next
obligation must describe the tape of these exact launches. -/
structure Record (e : j.RecoveryWindow) (r : Fin 3) extends Flight j e.y e.a e.u e.v r

/-- The same surviving core and the actual dates for each executable
Compute pass must be retained for all six windows. -/
def fitsSix (e : j.RecoveryWindow) (s : Six.Schedule e)
    (r : Fin 3) (p : Record e r) : Prop :=
  p.i = s.pivot ∧ p.a = s.ca r ∧ p.b = s.cb r ∧ ¬risk e (s.ca r) (s.cb r)

end

/-! ShelterInboxGoal · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Record -/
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
def dates (p : Record e r) := moment (Ribbon.receiver305 g) j e.y p.a p.b

def safe (p : Record e r) (i n : ℕ) :=
  Arrived (Ribbon.receiver305 g) j e.y p.a p.b i n (p.dates i n)

end Record
end

/-! ShelterFetch · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Record -/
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
variable (p : Record e r) {n : ℕ} {y : Fin 3}
theorem bounds (y : Fin 3) (i : ℕ) (on : i < j.s.Q) :
    heightAt j e.y i p.a + 7000 < jobBegin j.s r y ∧
    jobEnd j.s r y < heightAt j e.y i p.b := by
  have size := p.core.size
  have site : p.i < j.s.Q := Nat.lt_of_succ_lt p.core.inner.2
  have a : heightAt j e.y i p.a ≤ heightAt j e.y p.i p.a + j.s.Q :=
    pitch_distance (s:=j.s) (n:=j.s.Q)
      (p.run.passage.strip.rows p.a ⟨le_rfl,p.within.2.1.le⟩).2.1 site i on (by omega) (by omega)
  have b : heightAt j e.y p.i p.b ≤ heightAt j e.y i p.b + j.s.Q :=
    pitch_distance (s:=j.s) (n:=j.s.Q)
      (p.run.passage.strip.rows p.b ⟨p.within.2.1.le,le_rfl⟩).2.1 on p.i site (by omega) (by omega)
  rw [p.early] at a
  rw [p.late] at b
  constructor
  · unfold jobBegin
    unfold beginRound at a
    dsimp only
    omega
  have span : jobEnd j.s r y + 2*j.s.Q ≤ copyEnd (localVisit j.s 0) r (dataSlot y) := (jobSpan (Ribbon.receiver305 g) j r y).2.2
  have limit : copyEnd (localVisit j.s 0) r (dataSlot y) ≤ sendAge j.s r :=
    (Loading.room (Loading.paid (s:=j.s) 0 p.run.passage.room) r (dataSlot y)).2.2.1
  unfold sendAge Desk.begin at limit
  unfold endRound at b
  unfold Eval.unit at *
  omega

theorem cutAt (on : i < j.s.Q)
    (small : heightAt j e.y i p.a + 7000 < n) (late : n < heightAt j e.y i p.b) :
    p.safe i n := by
  let x := point j e.y i
  let strip := p.run.passage
  have life : MemberRun j.A x p.a p.b := strip.run on
  have lo : heightAt j e.y i p.a < n-1 := by omega
  have hi : n-1 < heightAt j e.y i p.b := by omega
  obtain ⟨q,v,l,m,call,pre,post,_⟩ := sourceAt life
    (Ballot.notCut strip.strip on strip.time) (n-1) 0 (fun _ => ()) (fun _ => ()) (by
      intro f k s change
      obtain ⟨w,act,eq⟩ := PairGrid.active (A:=j.A) f life s change
      exact ⟨w,act,eq,fun _ => (ite_self _).symm⟩) lo hi
  have h : ∃ t, Arrived (Ribbon.receiver305 g) j e.y p.a p.b i n t :=
    ⟨v,⟨(l.trans call.before).le,m⟩,post.trans (by omega),q,l,call,
      (congrArg Nat.succ pre).trans (by omega)⟩
  unfold safe dates Caller.Field.moment
  rw [dite_eq_left h]
  exact h.choose_spec

theorem onTime (on : i < j.s.Q) (low : jobBegin j.s r y ≤ n) (high : n ≤ jobEnd j.s r y) :
    p.safe i n := by
  exact p.cutAt on ((p.bounds y i on).1.trans_le low) (high.trans_lt (p.bounds y i on).2)

end Record
end

/-! ShelterBoot · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Record -/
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
theorem beforeInit (p : Record e r) : launchRoom j e.y p.a r := by
  intro n on
  have size := p.core.size
  have site : p.i < j.s.Q := Nat.lt_of_succ_lt p.core.inner.2
  have di : heightAt j e.y n p.a ≤ heightAt j e.y p.i p.a + j.s.Q :=
    pitch_distance (s:=j.s) (n:=j.s.Q)
      (p.run.passage.strip.rows p.a ⟨le_rfl,p.within.2.1.le⟩).2.1 site n on (by omega) (by omega)
  rw [p.early] at di
  have large := (interval j.s r p.run.passage.room).2.2.2
  unfold beginRound at di
  unfold WorkBand.threshold
  omega

end Record
end

/-! ShelterFeedGoal · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter -/
section
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading Loading.Adj
set_option maxRecDepth 3800
set_option maxHeartbeats 1600000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}
open Caller.Field Live.Parity.Height Live.Recover
def Record.home (p : Record e r) :=
  Ribbon.readBand ((Ribbon.receiver305 g).headerWidth j.n) Slot.util
    (Serving.snap j e.y p.dates (jobBegin j.s r 1))

end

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
theorem deck : Serving.Deck j e.y p.a p.b p.i (WorkBand.threshold j.s r) :=
  ⟨p.run.passage.strip,p.run.passage.room,p.run.passage.time,fun {_} => p.beforeInit _,
    fun {_ _} on lo hi h => p.run.passage.thawed p.beforeInit on lo hi (h.trans le_self_add)⟩

end Record
end

/-! DuetContinuous · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Duet -/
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
open Live.Parity
theorem reading (p : Record e r) (y : Fin 3) (on : i < j.s.Q) :
    let t := p.dates i (jobBegin j.s r y)
    t ∈ Set.Icc p.a p.b ∧ EarlyStrip.margin j p.a < t ∧
    Warp.ready (localVisit j.s 0) ≤ heightAt j e.y i t ∧
    heightAt j e.y i t + 1 < j.s.process := by
  have h := p.onTime on le_rfl (jobSpan (Ribbon.receiver305 g) j r y).2.1
  have eq : heightAt j e.y i (p.dates i (jobBegin j.s r y)) = jobBegin j.s r y := h.atAge
  dsimp only
  refine ⟨h.date,p.deck.heated on h.date.1 h.date.2 ?_,?_⟩
  · rw [eq]
    unfold WorkBand.threshold jobBegin
    dsimp only
    omega
  rw [eq]
  have late : jobEnd j.s r y + 2*j.s.Q ≤ copyEnd (localVisit j.s 0) r (dataSlot y) :=
    (jobSpan (Ribbon.receiver305 g) j r y).2.2
  have lim : copyEnd (localVisit j.s 0) r (dataSlot y) ≤ sendAge j.s r :=
    (Loading.room (Loading.paid (s:=j.s) 0 p.deck.room) r (dataSlot y)).2.2.1
  have endBound := (interval j.s r p.deck.room).2.2.1
  unfold sendAge Desk.begin at lim
  unfold resetAge at endBound
  unfold jobEnd at late
  have large := (stages j.s).1
  refine ⟨Legal.beforeReader j.s r y p.deck.room,?_⟩
  omega

end

/-! DuetTwoGoal · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Duet -/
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
/-- The actual calls of one isolated accepted recheck, with dates
indexed by the real address and age. -/
structure Round (e : j.RecoveryWindow) (s : Six.Schedule e) (h : Fin 6) (v : Fin 3) where
  a : Time
  b : Time
  c : ℕ → ℕ → Time
  left : Gate e s.pivot s.summit (startRead j.s h v) a
  right : Gate e s.pivot s.summit (endPad j.s h v) b
  spaced : a + 62000000*j.s.high < b
  dry : ¬ risk e a b
  deck : Serving.Deck j e.y a b s.pivot (readAge j.s h v)
  dates : Serving.Bounded j e.y a b c (readAge j.s h v) (stored j.s h v)

/-- For each bank rewrite at least two of its three check
computations have complete physical reads and writes. -/
def TwoGoal : Prop :=
  ∀ (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    (s : Six.Schedule e) (h : Fin 6),
    ∃ skip : Fin 3, ∀ v, v ≠ skip → Nonempty (Round e s h v)

end

/-! DuetGates · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Duet -/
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
theorem checkDates (s : Six.Schedule e) (h : Fin 6) (v : Fin 3) :
    ∃ a b, Gate e s.pivot s.summit (startRead j.s h v) a ∧
      Gate e s.pivot s.summit (endPad j.s h v) b ∧
      a + 62000000*j.s.high < b := by
  have room : 400000000 ≤ j.s.plan.R :=
    (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
  have bound : writeAge j.s h v + (localVisit j.s 0).code ≤ Warp.ready (localVisit j.s 0) := (between (Ribbon.receiver305 g) j h v).2.2.2
  have lim := Legal.dates j.s h room
  have start : j.s.compute ≤ startRead j.s h v := by
    unfold startRead
    exact (lim.1.trans le_self_add).trans le_self_add
  have size := s.above.core.size
  have spread : startRead j.s h v + 124000002 < endPad j.s h v := by
    rw [endPad,Legal.adjacent]
    omega
  have last : endPad j.s h v ≤ j.s.growing := by
    have big := (stages j.s).2
    unfold endPad
    omega
  obtain ⟨a,left⟩ := s.above.pass room start ((Nat.le_add_right _ _).trans (spread.le.trans last))
  obtain ⟨b,right⟩ := s.above.pass room (start.trans ((Nat.le_add_right _ _).trans spread.le)) last
  exact ⟨a,b,left,right,Gate.distant s.above left right spread⟩

end

/-! DuetTwo · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Duet -/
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
/-- Each of the six actual rewrites has at least two complete
rechecks on a real intact strip. The exceptional index may depend
on the rewrite. -/
theorem twoChecks : TwoGoal := by
  intro g j e s h
  let q := e
  have room : 400000000 ≤ j.s.plan.R :=
    (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
  choose a b runs using checkDates s h
  have far : Twenty.separated j.s (fun v => Six.padded j.s (a v) (b v)) := by
    apply Six.spaced (j:=j)
    intro v w le u du t dt
    exact Six.far s.above (runs v).2.1 (runs w).1
      (checkGap j.s h v w s.above.core.size le) du dt
  obtain ⟨bad,both⟩ := Twenty.good_two j.r j.h q.guarded far
  refine ⟨bad,?_⟩
  intro v ne
  have dry : ¬risk q (a v) (b v) := by
    rintro ⟨w,hit,left,right⟩
    exact Set.disjoint_left.mp (both v ne) (show w ∈ Six.padded j.s (a v) (b v)
      from ⟨left,right⟩) hit
  obtain ⟨enter,leave,span⟩ := runs v
  have lt := lt_of_le_of_lt le_self_add span
  have ok : a v + j.s.high ≤ b v := le_trans
    (add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 62000000)) _) span.le
  have strip : j.RimStrip e.y (a v) (b v) s.pivot :=
    (Gate.sound s.above room enter leave lt dry).1
  have pos : s.pivot < j.s.Q := Nat.lt_of_succ_lt s.above.core.inner.2
  have size := s.above.core.size
  have early (x : ℕ) (on : x < j.s.Q) : heightAt j e.y x (a v) + 7000 < readAge j.s h v := by
    have bound : heightAt j e.y x (a v) ≤ heightAt j e.y s.pivot (a v) + j.s.Q :=
      pitch_distance (s:=j.s) (n:=j.s.Q)
        (strip.rows (a v) ⟨le_rfl,lt.le⟩).2.1 pos x on (by omega) (by omega)
    have mark : heightAt j e.y s.pivot (a v) = startRead j.s h v := enter.age
    unfold readAge
    omega
  have deck := Six.deck strip room ok early
  have late (x : ℕ) (on : x < j.s.Q) : stored j.s h v < heightAt j e.y x (b v) := by
    have bound : heightAt j e.y s.pivot (b v) ≤ heightAt j e.y x (b v) + j.s.Q :=
      pitch_distance (s:=j.s) (n:=j.s.Q)
        (strip.rows (b v) ⟨lt.le,le_rfl⟩).2.1 on s.pivot pos (by omega) (by omega)
    have mark : heightAt j e.y s.pivot (b v) = endPad j.s h v := leave.age
    have edge : stored j.s h v ≤ writeAge j.s h v + (localVisit j.s 0).code :=
      (stageEdges (Ribbon.receiver305 g) j deck h v).2.1
    unfold endPad at mark
    omega
  obtain ⟨c,dates⟩ := Six.cuts deck late
  exact ⟨⟨a v,b v,c,enter,leave,span,dry,deck,dates⟩⟩

end

/-! DuetShieldGoal · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Duet -/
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
/-- One fixed symbol mask common to the predecessor and the two surviving votes. -/
def Shield (e : j.RecoveryWindow) (s : Six.Schedule e) (scar : Fin 2 → ℕ) :=
  scar 0 = 0 ∧ ∀ p, Twenty.outside scar p → p < checks j.s + 8 →
    ∀ bit, bit < 54*j.s.P →
      Curtain.carries e (54*j.s.P*p+bit) e.u s.summit

/-- If the preceding writer supplied a codeword outside this one mask,
even a strike during Legalize cannot change what an intact pass reads. -/
def StruckHome : Prop :=
  ∀ (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    (s : Six.Schedule e) {r : Fin 3} (p : Record e r),
    captures j.r j.h e.y e.u → fitsSix e s r p → ∀ scar, Shield e s scar →
    conforms (s:=j.s) (Ribbon.receiver305 g).scale scar (scanAt (Ribbon.receiver305 g) j e.y e.u) →
    p.home = Nineteen.letter j.r.tracks (Nineteen.block j.s j.L j.h e.y e.u)

end

/-! DuetColumn · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Duet -/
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
variable {s : Six.Schedule e} {d f : ℕ}
/-- The same physical member survives, even between two dry rechecks. -/
structure Column (e : j.RecoveryWindow) (s : Six.Schedule e) (i : ℕ) : Prop where
  on : i < j.s.Q
  first : members j.r j.h e.y e.u
  run : Curtain.carries e i e.u s.summit

theorem Column.warm (c : Column e s i) (date : t ∈ Set.Ico e.u s.summit)
    (hot : enter j.s ≤ heightAt j e.y i t) : j.pinTime e.u Twelve.reach ≤ t := by
  have room : 400000000 ≤ j.s.plan.R :=
    (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
  have warm : EarlyStrip.margin j e.u < t := by
    by_contra! cold
    have drift : heightAt j e.y i t ≤ heightAt j e.y i e.u + 2*2820+2 :=
      j.body_drift (n:=2820) (c.run.1.during le_rfl date.1 date.2.le)
        (by rw [Nat.cast_ofNat];exact cold)
        (fun w m => c.run.2.1 w ⟨m.1,m.2.trans_lt date.2⟩)
    have inside : s.pivot < j.s.Q := Nat.lt_of_succ_lt s.above.core.inner.2
    have on := c.on
    have dist := pitch_distance (s:=j.s) (n:=j.s.Q) c.first.2.1 inside i on (by omega) (by omega)
    have smallAge : heightAt j e.y s.pivot e.u + 4223 ≤ j.s.Q := s.above.start
    have ⟨size,_⟩ := stages j.s
    have := compute j.s room
    change (stateRow j.r j.h e.y e.u s.pivot).age.val + 4223 ≤ j.s.Q at smallAge
    change heightAt j e.y i t ≤ (stateRow j.r j.h e.y e.u i).age.val + _ + _ at drift
    unfold enter at hot
    omega
  refine le_trans ?_ warm.le
  rw [Stage.pin_cost]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

theorem Column.mono (c : Column e s i) (date : t ∈ Set.Ico e.u s.summit)
    (hot : enter j.s ≤ heightAt j e.y i t) (tv : t ≤ v) (endAt : v ≤ s.summit) :
    heightAt j e.y i t ≤ heightAt j e.y i v :=
  Curtain.clock c.run (c.warm date hot) tv endAt

theorem Column.position (c : Column e s i) (date : t ∈ Set.Ico e.u s.summit) :
    (j.cell (j.h (point j e.y i) t)).2.core.val.addr.val = i :=
  Curtain.atPitch (e:=e) (Gap15.affordable (s:=j.s) ((show 400000000 ≤ 2*SelfOrg.cost by decide).trans
    (Assembly.receiver.large g))) c.run c.first c.on ⟨date.1,date.2.le⟩

end

/-! DuetBeat · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Duet -/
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
variable {s : Six.Schedule e} {d f : ℕ}
structure Beat (e : j.RecoveryWindow) (s : Six.Schedule e)
    (i d : ℕ) (t : Time) : Prop where
  date : t ∈ Set.Ico e.u s.summit
  age : heightAt j e.y i t = d
  rose : ∃ q, e.u < q ∧ PhysicalRead j.A (point j e.y i) q t ∧ heightAt j e.y i q + 1 = d

/-- At one protected pitch every required age has a physical call. -/
theorem Column.crossing (c : Column e s i) (date : v ∈ Set.Ico e.u s.summit)
    (lo : enter j.s ≤ d) (hi : d ≤ heightAt j e.y i v) :
    ∃ t, Beat e s i d t := by
  have room : 400000000 ≤ j.s.plan.R :=
    (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
  have inside : s.pivot < j.s.Q := Nat.lt_of_succ_lt s.above.core.inner.2
  have on := c.on
  have dist := pitch_distance (s:=j.s) (n:=j.s.Q) c.first.2.1 inside i on (by omega) (by omega)
  have smallAge : (stateRow j.r j.h e.y e.u s.pivot).age.val + 4223 ≤ j.s.Q := s.above.start
  have low : heightAt j e.y i e.u < d-1 := by
    change (stateRow j.r j.h e.y e.u i).age.val < _
    have ⟨size,_⟩ := stages j.s
    have := compute j.s room
    unfold enter at lo
    omega
  have life := c.run.1.during le_rfl date.1 date.2.le
  obtain ⟨q,x,l,r,call,pre,post,_⟩ := sourceAt life
    (fun w m => c.run.2.1 w ⟨m.1,m.2.trans_lt date.2⟩)
    (d-1) 0 (fun _ => ()) (fun _ => ()) (by
      intro a k l change
      obtain ⟨w,act,eq⟩ := PairGrid.active (A:=j.A) a life l change
      exact ⟨w,act,eq,fun _ => (ite_self _).symm⟩) low
    (show d-1 < heightAt j e.y i v by omega)
  exact ⟨x,⟨(l.trans call.before).le,r.trans_lt date.2⟩,post.trans (by omega),
    q,l,call,(congrArg Nat.succ pre).trans (by omega)⟩

theorem Beat.before (b : Beat e s i d t) (c : Column e s i)
    (lo : enter j.s ≤ d) (date : v ∈ Set.Ico e.u s.summit)
    (age : d ≤ heightAt j e.y i v) : t ≤ v := by
  by_contra! earlier
  obtain ⟨q,_,rose,old⟩ := b.rose
  by_cases x : v ≤ q
  · have up := c.mono date (lo.trans age) x (rose.before.trans b.date.2).le
    omega
  have same : heightAt j e.y i v = heightAt j e.y i q :=
    congrArg (fun z => (j.A.F z).age.val) (rose.held v (le_of_not_ge x) earlier)
  omega

end

/-! DuetHeld · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Duet -/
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
variable {s : Six.Schedule e} {d f : ℕ}
/-- For an intact rail only the local program instruction matters.
Both endpoints are the first calls to attain their ages. -/
theorem Column.keep {idx : ℕ} (c : Column e s i)
    (first : Beat e s i d u) (last : Beat e s i f v) (early : enter j.s ≤ d)
    (order : d ≤ f) (late : f < j.s.process) (low : idx < 60)
    (ops : ∀ z, d ≤ z → z < f → sets ((localVisit j.s i).compute (Live.clock j.s z)) idx .keep) :
    Serving.plane j e.y v i idx = Serving.plane j e.y u i idx := by
  have uv := first.before c early last.date (order.trans_eq last.age.symm)
  let A := Ribbon.receiver305 g
  let x := point j e.y i
  let read := Caller.Field.pin A j idx
  have small : idx < Live.Ribbon.count := low.trans_le (by decide)
  let run := c.run.1.during first.date.1 uv last.date.2.le
  obtain ⟨l⟩ := PairGrid.build j.ground.regular.finite x x uv
  have each (n : ℕ) (bound : n ≤ l.n) :
      read (j.h x (l.date n)) = read (j.h x u) := by
    induction n with
    | zero => rw [l.first]
    | succ n ih =>
      have prev := Nat.le_of_succ_le bound
      refine Eq.trans ?_ (ih prev)
      by_cases same : j.h x (l.date (n+1)) = j.h x (l.date n)
      · exact congrArg read same
      obtain ⟨w,act,eq⟩ := PairGrid.active (A:=j.A) l run bound same
      have held : j.h x w = j.h x (l.date n) := eq
      have left := (l.point prev).1
      have right := (l.point prev).2.1
      have date : l.date n ∈ Set.Ico e.u s.summit :=
        ⟨first.date.1.trans left, right.trans_lt last.date.2⟩
      have hot : d ≤ heightAt j e.y i (l.date n) :=
        first.age.ge.trans (c.mono first.date (early.trans_eq first.age.symm) left date.2.le)
      have cool : heightAt j e.y i (l.date n) < f := by
        by_contra! late
        have le := last.before c (early.trans order) date late
        exact (l.strict n (n+1) (by omega) bound).not_ge
          ((l.point bound).2.1.trans le)
      have site := c.position date
      have live : (j.cell (j.h x (l.date n))).2.kind = .member :=
        run.live _ ⟨left,right⟩
      have kept : (j.cell (j.h x (l.date (n+1)))).2.kind = .member :=
        run.live _ ⟨(l.point bound).1,(l.point bound).2.1⟩
      have off : (A.frame.cell j.n (j.h x w)).2.core.val.age.val ≠ j.s.U-1 := by
        rw [held]
        have := (stages j.s).2
        change heightAt j e.y i (l.date n) ≠ j.s.U-1
        omega
      obtain ⟨aux,adv,⟨head,old⟩,bits⟩ := Caller.Field.fullStep (n:=j.n) A act.called
        (show (j.cell (j.h x (l.date (n+1)))).2.kind.live by rw [kept];decide) off
      let z := Caller.Field.sampleAt A j e.y i w
      have face : z.center.head = Live.face (j.cell (j.h x (l.date n))).2
          (Caller.bank A.frame j.n (j.h x (l.date n))).fresh := by
        rw [← held];exact head
      have sameMem : z.center.old = Caller.bank A.frame j.n (j.h x (l.date n)) := by
        rw [← held];exact old
      have now : z.center.head.age = heightAt j e.y i (l.date n) := by rw [face];rfl
      have pos : z.center.head.addr = i := by rw [face];exact site
      have bound : j.s.compute ≤ z.center.head.age :=
        (Nat.le_add_right _ _).trans (early.trans (hot.trans_eq now.symm))
      have reply := Legal.assigned (k:=idx) (s:=j.s) z adv aux
        (by rw [face];exact decide_eq_true live) bound (by rw [now];omega)
        (Or.inl low) (cmd:=.keep) (by
          rw [now,pos]
          exact ops _ hot cool)
      rw [sameMem] at reply
      exact (bits idx small).trans reply
  have good := each _ le_rfl
  rw [l.last] at good
  exact good

end

/-! DuetSpare · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Duet -/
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
variable {s : Six.Schedule e} {d f : ℕ}
theorem Column.spare {l : ℕ} (c : Column e s i) (h : Fin 6) (lane : Bool)
    (x : Beat e s i d u) (y : Beat e s i f v) (df : d ≤ f)
    (low : cycleAt j.s h ≤ d) (high : f ≤ leave j.s h)
    (fit : l < 30) (ordinary : l ≠ Slot.decoded)
    (source : l = bank h → f ≤ Legal.ballot j.s h)
    (checks : ∀ v : Fin 3, l = Slot.check v.val → Legal.stored j.s h v ≤ d) :
    Serving.plane j e.y v i (Slot.box l lane) =
    Serving.plane j e.y u i (Slot.box l lane) := by
  have room : 400000000 ≤ j.s.plan.R :=
    (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
  have stop := (endBounds j.s h room).2.2
  refine c.keep x y ((Nat.le_add_right _ _).trans low) df (high.trans_lt stop) (railLow fit lane) ?_
  intro n past before
  by_cases done : Legal.ballot j.s h ≤ n
  · rw [votes i room done (before.trans_le high)]
    exact tallySpare (fun eq => before.not_ge ((source eq).trans done)) lane
  rcases checkCall i room (low.trans past) (not_le.mp done) with
    rest | ⟨t,decode⟩ | ⟨v,encode⟩
  · rw [rest]; exact setsOfSilent noJob
  · rw [decode];exact decodeSpare (Ribbon.receiver305 g) j h c.on fit ordinary lane
  rw [encode]
  apply encodeSpare (Ribbon.receiver305 g) j v c.on fit lane
  by_cases diff : l = Slot.check v.val
  · have charge := checks v diff
    unfold Legal.stored pulseStart Pulse.endAge at charge
    right
    change 2*j.s.Q + 3*(Legal.shape j.s v).duration ≤ n - writeAge j.s h v
    omega
  exact Or.inl diff

theorem Column.store {h : Fin 6} {k : Fin 3} (c : Column e s i) (lane : Bool)
    (x : Beat e s i (Legal.stored j.s h k) u) (y : Beat e s i (leave j.s h) v) :
    Serving.plane j e.y v i (Slot.box (Slot.check k.val) lane) =
    Serving.plane j e.y u i (Slot.box (Slot.check k.val) lane) := by
  have room : 400000000 ≤ j.s.plan.R :=
    (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
  have small : bank h ≤ 3 := (Systematic.source_limits _).2
  have start : cycleAt j.s h ≤ Legal.stored j.s h k := by
    rw [Legal.stored,pulseStart,Pulse.endAge,Legal.adjacent]
    simp only [startRead];omega
  have order := (storedBy (Ribbon.receiver305 g) j h k).2.trans
    (endBounds j.s h room).2.1.le
  refine c.spare h lane x y order start le_rfl
    (by unfold Slot.check;omega) (by unfold Slot.check Slot.decoded;omega)
    (by intro e;unfold Slot.check at e;omega) ?_
  intro w eq
  have both : k = w := Fin.ext (by unfold Slot.check at eq;omega)
  rw [both]

end

/-! DuetStamp · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Duet -/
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
variable {s : Six.Schedule e} {d f : ℕ}
/-- At the last age of a tally the actual local operation is the
majority of those three local checks, which that operation preserves. -/
theorem Column.stamp {h : Fin 6} (c : Column e s i) (lane : Bool)
    (atVote : Beat e s i (leave j.s h) t) :
    Serving.plane j e.y t i (Slot.box (bank h) lane) =
    Live.majority
      (Serving.plane j e.y t i (Slot.box (Slot.check 0) lane))
      (Serving.plane j e.y t i (Slot.box (Slot.check 1) lane))
      (Serving.plane j e.y t i (Slot.box (Slot.check 2) lane)) := by
  let A := Ribbon.receiver305 g
  let x := point j e.y i
  have room : 400000000 ≤ j.s.plan.R :=
    (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
  obtain ⟨early,low,high⟩ := endBounds j.s h room
  obtain ⟨q,l,call,age⟩ := atVote.rose
  have date : q ∈ Set.Ico e.u s.summit := ⟨l.le,call.before.trans atVote.date.2⟩
  have live : (j.cell (j.h x q)).2.kind = .member := c.run.1.live q ⟨l.le,date.2.le⟩
  have kept : (j.cell (j.h x t)).2.kind = .member :=
    c.run.1.live t ⟨atVote.date.1,atVote.date.2.le⟩
  obtain ⟨aux,adv,⟨head,_⟩,bits⟩ := Caller.Field.fullStep (n:=j.n) A call.called
    (show (j.cell (j.h x t)).2.kind.live by rw [kept];decide)
    (c.run.2.1 q date).ne
  let z := Caller.Field.sampleAt A j e.y i q
  have face : z.center.head = Live.face (j.cell (j.h x q)).2
    (Caller.bank A.frame j.n (j.h x q)).fresh := head
  have now : z.center.head.age = heightAt j e.y i q := by rw [face];rfl
  have pos : z.center.head.addr = i := by rw [face];exact c.position date
  have due : Legal.ballot j.s h ≤ heightAt j e.y i q := by omega
  have reply (l : ℕ) (small : l < 30) (cmd : Act)
      (work : sets (tally (bank h) (Slot.check 0)) (Slot.box l lane) cmd) :
      Serving.plane j e.y t i (Slot.box l lane) =
      actBit (Live.Caller.PulseIO.operand z) (z.center.old.narrow (Slot.box l lane)) cmd := by
    have has := railLow small lane
    have step := Legal.assigned (k:=Slot.box l lane) (s:=j.s) z adv aux
      (by rw [face];exact decide_eq_true live) (by rw [now];exact early.trans due)
      (by rw [now];omega) (Or.inl has) (cmd:=cmd) (by
        rw [now,pos]
        change sets ((localVisit j.s i).compute (Live.clock j.s (heightAt j e.y i q))) _ _
        rw [votes i room due (by omega)];exact work)
    exact (bits _ (has.trans_le (by decide))).trans step
  have read (v : Fin 3) :
      Serving.plane j e.y t i (Slot.box (Slot.check v.val) lane) =
      Live.Caller.PulseIO.operand z (none,Slot.box (Slot.check v.val) lane) := by
    have cost : Slot.check v.val < 30 := by unfold Slot.check;omega
    have small : bank h ≤ 3 := (Systematic.source_limits _).2
    rw [Live.Caller.PulseIO.ground z (Or.inl (railLow cost lane)) rfl]
    exact reply _ cost .keep (tallySpare (by unfold Slot.check;omega) lane)
  refine (reply _ (bank_small h) (Legal.choice lane) (tallyVote h lane)).trans ?_
  exact (congrArg₂ (fun x y => Live.majority x y
    (Serving.plane j e.y t i (Slot.box (Slot.check 2) lane))) (read 0) (read 1) |>.trans
    (congrArg (Live.majority _ _) (read 2))).symm

end

/-! DuetIntake · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Duet -/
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
variable {s : Six.Schedule e} {d f : ℕ}
/-- No earlier rewrite addresses the utility bank. Even unrelated
interrupted checks for the two outside banks leave it alone. -/
theorem Column.intake (c : Column e s i) (lane : Bool) {n : ℕ} (limit : n ≤ 4)
    (b : Beat e s i (enter j.s + n * (localVisit j.s 0).legalPeriod) t) :
    Serving.plane j e.y t i (Slot.box Slot.util lane) =
    Serving.plane j e.y e.u i (Slot.box Slot.util lane) := by
  induction n generalizing t with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero] at b
    refine arrivalBit lane b.date.1 c.on (c.run.1.during le_rfl b.date.1 b.date.2.le) ?_
    intro w atW
    have date : w ∈ Set.Ico e.u s.summit := ⟨atW.1,atW.2.trans b.date.2⟩
    exact ⟨lt_of_not_ge (fun h => atW.2.not_ge (b.before c le_rfl date h)),c.position date⟩
  | succ n ih =>
    let h : Fin 6 := ⟨n,by omega⟩
    have order : cycleAt j.s h ≤ leave j.s h := Nat.le_add_right _ _
    have edge : leave j.s h = enter j.s + (n+1) * (localVisit j.s 0).legalPeriod := by
      rw [leave,cycleAt,Nat.succ_mul,Nat.add_assoc]
    rw [←edge] at b
    obtain ⟨v,x⟩ := c.crossing b.date (show enter j.s ≤ cycleAt j.s h from Nat.le_add_right _ _)
      (order.trans_eq b.age.symm)
    have distinct : Slot.util ≠ bank h := by
      exact (show ∀ w : Fin 6, w.val < 4 → Slot.util ≠ bank w by decide) h limit
    refine Eq.trans (c.spare h lane x b order le_rfl le_rfl (l:=Slot.util)
      (by decide) (by decide) (fun eq => False.elim (distinct eq)) ?_) (ih (by omega) x)
    intro k impossible
    unfold Slot.util Slot.check at impossible
    omega

theorem Column.beforeRead {h : Fin 6} {k : Fin 3} (c : Column e s i) (lane : Bool)
    (start : Beat e s i (cycleAt j.s h) u) (stop : Beat e s i (readAge j.s h k) v) :
    Serving.plane j e.y v i (Slot.box Slot.util lane) =
      Serving.plane j e.y u i (Slot.box Slot.util lane) := by
  have room : 400000000 ≤ j.s.plan.R :=
    (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
  have bound : readAge j.s h k ≤ Legal.ballot j.s h := by
    have p := between (Ribbon.receiver305 g) j h k
    have later : writeAge j.s h k ≤ Legal.stored j.s h k := by
      unfold Legal.stored pulseStart Pulse.endAge;omega
    exact le_trans (p.2.1.trans p.2.2.1)
      (later.trans (storedBy (Ribbon.receiver305 g) j h k).2)
  refine c.spare h lane start stop (by simp only [readAge,startRead];omega) le_rfl
    (bound.trans (endBounds j.s h room).2.1.le) (by decide) (by decide) (fun _ => bound) ?_
  intro q impossible
  unfold Slot.util Slot.check at impossible
  omega

end

/-! DuetRound · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Duet -/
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
variable {s : Six.Schedule e} {d f : ℕ}
theorem Round.beats {h : Fin 6} {k : Fin 3} (a : Round e s h k) (on : i < j.s.Q) :
    Beat e s i (readAge j.s h k) (a.c i (readAge j.s h k)) ∧
    Beat e s i (Legal.stored j.s h k) (a.c i (Legal.stored j.s h k)) := by
  have order : readAge j.s h k ≤ Legal.stored j.s h k := by
    have p := between (Ribbon.receiver305 g) j h k
    exact le_trans (p.2.1.trans p.2.2.1) ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have beat (z : ℕ) (l : readAge j.s h k ≤ z) (r : z ≤ Legal.stored j.s h k) :
      Beat e s i z (a.c i z) := by
    obtain ⟨dt,age,q,lo,call,before⟩ := a.dates.cut i on z l r
    exact ⟨⟨a.left.lo.le.trans dt.1,dt.2.trans_lt a.right.hi⟩,age,q,
      a.left.lo.trans lo,call,before⟩
  exact ⟨beat _ le_rfl order,beat _ order le_rfl⟩

theorem Column.staging {h : Fin 6} {k : Fin 3} (c : Column e s i) (a : Round e s h k) :
    ∃ t, Beat e s i (cycleAt j.s h) t := by
  have r := (a.beats c.on).1
  exact c.crossing r.date (Nat.le_add_right _ _)
    (le_trans (show cycleAt j.s h ≤ readAge j.s h k by simp only [readAge,startRead];omega) r.age.ge)

end

/-! DuetDigit · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Duet -/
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
variable {s : Six.Schedule e} {d f : ℕ}
variable {scar : Fin 2 → ℕ}
theorem Shield.column (protect : Shield e s scar) (cap : captures j.r j.h e.y e.u)
    (p : Fin (checks j.s+8)) (away : Twenty.outside scar p.val)
    (k : Fin (RS.width (degree j.s (Ribbon.receiver305 g).degree))) :
    Column e s (posAt j.s (Ribbon.receiver305 g).degree p k) := by
  let A := Ribbon.receiver305 g
  have first : members j.r j.h e.y e.u := (cap.2.1 _ le_rfl le_self_add).1
  have width := Height.width j.s A.scale
  have fit : k.val < 54*j.s.P := k.isLt.trans_eq width
  unfold posAt
  rw [congrArg (fun w => w*p.val+k.val) width]
  refine ⟨?_,first,protect.2 p.val away p.isLt k.val fit⟩
  have below : 54*j.s.P*p.val + k.val < (p.val+1)*(54*j.s.P) := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm p.val]
    exact Nat.add_lt_add_left fit _
  exact below.trans_le ((Nat.mul_le_mul_right _ p.isLt).trans (Height.header j.s A.scale))

end

/-! DuetSlate · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Duet -/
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
variable {s : Six.Schedule e} {d f : ℕ}
variable {scar : Fin 2 → ℕ}
def oldAt (e : j.RecoveryWindow) := scanAt (Ribbon.receiver305 g) j e.y e.u

def priorAt (e : j.RecoveryWindow) :=
  Ribbon.readBand ((Ribbon.receiver305 g).headerWidth j.n) Slot.util (oldAt e)

/-- One symbol mask tracks the same physical bits across independently timed jobs. -/
def CarriesAt (e : j.RecoveryWindow) (s : Six.Schedule e)
    (scar : Fin 2 → ℕ) (d : ℕ) (w : Slate j) :=
  ∀ p : Fin (checks j.s+8), Twenty.outside scar p.val →
    ∀ k : Fin (RS.width (degree j.s (Ribbon.receiver305 g).degree)),
    let i := posAt j.s (Ribbon.receiver305 g).degree p k
    ∀ t, Beat e s i d t →
    Serving.plane j e.y t i (Slot.box Slot.util (laneAt j.s p)) = w p k

theorem Shield.initial (protect : Shield e s scar) (cap : captures j.r j.h e.y e.u) :
    CarriesAt e s scar (cycleAt j.s 4)
      (Ribbon.wordAt (checks j.s) (degree j.s (Ribbon.receiver305 g).degree) Slot.util (oldAt e)) := by
  intro p away k i t beat
  let A := Ribbon.receiver305 g
  have c := protect.column cap p away k
  rw [digit]
  exact (c.intake (laneAt j.s p) (n:=4) le_rfl beat).trans
    (Caller.link A.frame j.n (block j.s j.L j.h e.y e.u) i c.on _).symm

theorem CarriesAt.read {w : Slate j} {h : Fin 6} {k : Fin 3}
    (fixed : CarriesAt e s scar (cycleAt j.s h) w)
    (protect : Shield e s scar) (cap : captures j.r j.h e.y e.u) (a : Round e s h k) :
    ∀ p : Fin (checks j.s+8), Twenty.outside scar p.val →
    Ribbon.wordAt (checks j.s) (degree j.s (Ribbon.receiver305 g).degree) Slot.util
      (Serving.snap j e.y a.c (readAge j.s h k)) p = w p := by
  intro p away
  funext l
  have c := protect.column cap p away l
  obtain ⟨t,beat⟩ := c.staging a
  let lane := laneAt j.s p
  have own : Pulse.own (Slot.box Slot.util lane) := Or.inl (railLow (by decide : Slot.util < 30) lane)
  rw [digit,Serving.snap,ite_eq_left own]
  exact (c.beforeRead lane beat (a.beats c.on).1).trans (fixed p away l t beat)

end

/-! DuetTally · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Duet -/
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
variable {s : Six.Schedule e} {d f : ℕ}
variable {scar : Fin 2 → ℕ}
def TruthAt (e : j.RecoveryWindow) (s : Six.Schedule e) (h : Fin 6) :=
  ∀ k : Fin 3, ∀ a : Round e s h k,
    Ribbon.readBand ((Ribbon.receiver305 g).headerWidth j.n) (bank h)
      (Serving.snap j e.y a.c (readAge j.s h k)) = priorAt e

def rebuilt (e : j.RecoveryWindow) : Slate j := Ribbon.canonical (Ribbon.receiver305 g).scale (priorAt e)

/-- Every intact check produces the same vote on each symbol outside
the mask. The actual tally can tolerate a different failed check per rewrite. -/
theorem Shield.promote {h : Fin 6} (protect : Shield e s scar) (cap : captures j.r j.h e.y e.u)
    (util : bank h = Slot.util) (reads : TruthAt e s h) :
    CarriesAt e s scar (leave j.s h) (rebuilt e) := by
  intro p away l i t beat
  let A := Ribbon.receiver305 g
  have c := protect.column cap p away l
  let lane := laneAt j.s p
  have stamp := c.stamp lane beat
  rw [util] at stamp
  refine stamp.trans ?_
  obtain ⟨skip,good⟩ := twoChecks g s h
  refine Ribbon.voted
    (fun k => Serving.plane j e.y t i (Slot.box (Slot.check k.val) lane)) _ skip ?_
  intro k ok
  obtain ⟨a⟩ := good k ok
  have vote := single g e.y h k a.deck a.dates
  dsimp only at vote
  rw [reads k a] at vote
  have row := congrFun (congrFun vote p) l
  have small : Slot.check k.val < 30 := by unfold Slot.check;omega
  have own : Pulse.own (Slot.box (Slot.check k.val) lane) := Or.inl (railLow small lane)
  rw [digit,Serving.snap,ite_eq_left own] at row
  exact (c.store lane (a.beats c.on).2 beat).trans row

/-- The first utility rewrite sees the original code off the shield.
This uses no intact-control assumption for the other four rewrites. -/
theorem Shield.firstRewrite (protect : Shield e s scar) (cap : captures j.r j.h e.y e.u)
    (source : conforms (s:=j.s) (Ribbon.receiver305 g).scale scar (oldAt e)) :
    CarriesAt e s scar (leave j.s 4) (rebuilt e) := by
  apply protect.promote cap (by rfl)
  intro k a
  exact readScar (s:=j.s) (Ribbon.receiver305 g).scale ((Ribbon.receiver305 g).headerWidth j.n)
    source ((protect.initial cap).read protect cap a)

/-- The second rewrite corrects from the first vote outside exactly the
same mask, with independent choice of which reader was interrupted. -/
theorem Shield.secondRewrite (protect : Shield e s scar) (cap : captures j.r j.h e.y e.u)
    (first : CarriesAt e s scar (leave j.s 4) (rebuilt e)) :
    CarriesAt e s scar (leave j.s 5) (rebuilt e) := by
  have edge : leave j.s 4 = cycleAt j.s 5 := by
    simp only [leave,cycleAt,show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val = 5 from rfl]
    omega
  rw [edge] at first
  apply protect.promote cap (by rfl)
  intro k a
  let A := Ribbon.receiver305 g
  have same := first.read protect cap a
  refine (Ribbon.idempotent (s:=j.s) A.scale (A.headerWidth j.n) _ (x:=oldAt e) (l':=Slot.util) ?_).1
  refine burst_apart (β:=2) (t:=2) ⟨scar,?_⟩
  intro p ne
  by_contra miss
  exact ne (same p (fun n q => miss ⟨n,q⟩))

end

/-! DuetStruck · namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter namespace Duet -/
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
variable {s : Six.Schedule e} {d f : ℕ}
variable {scar : Fin 2 → ℕ}
theorem Column.latched (c : Column e s i) (p : Record e r) (ok : fitsSix e s r p) (lane : Bool) :
    ∃ t, Beat e s i (leave j.s 5) t ∧
      Serving.snap j e.y p.dates (jobBegin j.s r 1) i (Slot.box Slot.util lane) =
      Serving.plane j e.y t i (Slot.box Slot.util lane) := by
  have eq : leave j.s 5 = Warp.ready (localVisit j.s 0) := by
    simp only [leave,cycleAt,enter,Warp.ready,show (5 : Fin 6).val = 5 from rfl]
    change j.s.compute + Eval.unit j.s + 5*(localVisit j.s 0).legalPeriod +
      (localVisit j.s 0).legalPeriod = j.s.compute + (Eval.unit j.s + 6*(localVisit j.s 0).legalPeriod)
    omega
  rw [eq]
  obtain ⟨date,_,ready,last⟩ := reading p 1 c.on
  have latest := ok.2.2.1.trans_lt (s.compute r).right.hi
  have start := p.within.1.trans date.1
  have finish := date.2.trans_lt latest
  have le : enter j.s ≤ Warp.ready (localVisit j.s 0) := by
    rw [← eq]
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  obtain ⟨t,beat⟩ := c.crossing ⟨start,finish⟩ le ready
  have hold := beat.before c le ⟨start,finish⟩ ready
  have inside : Pulse.own (Slot.box Slot.util lane) := Or.inl (railLow (by decide : Slot.util < 30) lane)
  refine ⟨t,beat,?_⟩
  rw [Serving.snap,ite_eq_left inside]
  refine retained 1 lane hold c.on (c.run.1.during beat.date.1 hold finish.le) ?_
  intro w atW
  have current : w ∈ Set.Ico e.u s.summit :=
    ⟨beat.date.1.trans atW.1,atW.2.trans_lt finish⟩
  have bottom := c.mono beat.date (le.trans_eq beat.age.symm) atW.1 current.2.le
  have hot := beat.age.ge.trans bottom
  have top := c.mono current (le.trans hot) atW.2 finish.le
  exact ⟨hot,lt_of_le_of_lt (Nat.add_le_add_right top _) last,c.position current⟩

/-- The actual home input at a surviving launch is exactly the capture
word if that capture had one codeword outside this same damage mask. -/
theorem struckHome : StruckHome := by
  intro g j e s r p cap ok scar protect source
  have fixed := protect.secondRewrite cap (protect.firstRewrite cap source)
  let A := Ribbon.receiver305 g
  refine Eq.trans (b:=priorAt e) ?_
    (Ribbon.installedReads (p:=A.frame) (n:=j.n) A.scale (A.headerWidth j.n)
      (block j.s j.L j.h e.y e.u))
  unfold Record.home priorAt
  refine (Ribbon.idempotent (s:=j.s) A.scale (A.headerWidth j.n) _ (x:=oldAt e) (l':=Slot.util) ?_).1
  refine burst_apart (β:=2) (t:=2) ⟨scar,?_⟩
  intro z ne
  by_contra miss
  have away : Twenty.outside scar z.val := fun n q => miss ⟨n,q⟩
  refine ne ?_
  funext k
  rw [digit]
  have c := protect.column cap z away k
  obtain ⟨t,b,read⟩ := c.latched p ok (laneAt j.s z)
  exact read.trans (fixed z away k t b)

end

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any

#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.Any.struckHome
