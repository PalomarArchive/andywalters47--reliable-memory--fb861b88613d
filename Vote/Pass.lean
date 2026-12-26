module

public import Gacs.Paper.Frontier.ShelterFeed
public import Gacs.Paper.Frontier.RowStep

/-! CLAUDE_1, 22 December 2026. §§19.3–5, 20. The lab's per-pass input files (ShelterFetch, Source, Job,
Tagged, Boot, Deck, Panel) for a general recovery window. What an undamaged pass computes is the
transition of the input it physically read at its launch. No common date or home word is assumed. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Any
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading Loading.Adj
set_option maxRecDepth 3800
set_option maxHeartbeats 1600000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.RecoveryWindow}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}
open Caller.Field Live.Parity.Height Live.Recover

structure Record (e : j.RecoveryWindow) (r : Fin 3) extends Flight j e.y e.a e.u e.v r

namespace Record
def dates (p : Record e r) := moment (Ribbon.receiver305 g) j e.y p.a p.b

def column (d : Bool) : Fin 3 := if d then 2 else 0

def notice (p : Record e r) (d : Bool) (i : ℕ) := p.dates i (jobBegin j.s r (column d))

def safe (p : Record e r) (i n : ℕ) :=
  Arrived (Ribbon.receiver305 g) j e.y p.a p.b i n (p.dates i n)

def seen (p : Record e r) (d : Bool) :=
  Ribbon.readBand ((Ribbon.receiver305 g).headerWidth j.n) (Slot.retrieved d)
    (Serving.snap j e.y p.dates (jobBegin j.s r (column d)))
end Record

def Record.home (p : Record e r) :=
  Ribbon.readBand ((Ribbon.receiver305 g).headerWidth j.n) Slot.util
    (Serving.snap j e.y p.dates (jobBegin j.s r 1))

namespace Record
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

namespace Record
variable (p : Record e r) (d : Bool)

theorem spaced (s : Level) (r : Fin 3) (room : 400000000 ≤ s.plan.R) (d : Bool) :
    beginRound s r + 2*(347*s.Q) ≤ slotStart s r d ∧
    slotStart s r d+347*s.Q ≤ resetAge s r := by
  let x : Live.Visit := ⟨s,0,305⟩
  have cost : 6*x.legalPeriod+5*x.code+6*s.Q ≤ Eval.unit s :=
    (x.phase (le_trans (show Live.calendarFee 305 ≤ 400000000 by decide) room)).1
  have fee : Live.Systematic.pre x r.val ≤ 6*x.legalPeriod := by
    unfold Live.Systematic.pre;split <;> omega
  have len : x.code = 347*s.Q := rfl
  change Wave.origin s r+Eval.unit s-2*s.Q + 2*(347*s.Q) ≤
      Wave.origin s r+Eval.unit s+Live.Systematic.pre x r.val+(if d then 4 else 2)*x.code ∧
    Wave.origin s r+Eval.unit s+Live.Systematic.pre x r.val+(if d then 4 else 2)*x.code+
      347*s.Q ≤ Wave.origin s r+2*Eval.unit s
  cases d <;> simp only [Bool.false_eq_true,↓reduceIte] <;> omega

theorem margin (i : ℕ) (on : i < j.s.Q) : heightAt j e.y i p.a + 7000 < slotStart j.s r d := by
  have size := p.core.size
  have site : p.i < j.s.Q := Nat.lt_of_succ_lt p.core.inner.2
  have di : heightAt j e.y i p.a ≤ heightAt j e.y p.i p.a + j.s.Q :=
    pitch_distance (s:=j.s) (n:=j.s.Q)
      (p.run.passage.strip.rows p.a ⟨le_rfl,p.within.2.1.le⟩).2.1 site i on (by omega) (by omega)
  rw [p.early] at di
  have := (spaced j.s r p.run.passage.room d).1
  omega
end Record

namespace Record
variable (p : Record e r) (d : Bool)

theorem same (on : i < j.s.Q) {n : ℕ} (pos : 0 < n) (small : n < 347*j.s.Q)
    (obs : spotted j e.y p.a p.b (slotStart j.s r d) i n v) :
    laneAt j e.y (tag (Ribbon.receiver305 g) j d) i v =
      (Post.memory j e.y i (p.run.boot i)).narrow (rowRail d) := by
  let date : Time := p.run.boot i
  have atBoot := p.run.launch i on
  have phase := obs.2
  have high := (spaced j.s r p.run.passage.room d).2
  have earlier : v ≤ date := by
    by_contra! bad
    have le := p.run.passage.strip.monotone on atBoot.warm.le bad.le obs.1.2
    change heightAt j e.y i (p.run.boot i) ≤ heightAt j e.y i v at le
    rw [atBoot.post] at le
    omega
  have ahead : slotStart j.s r d ≤ heightAt j e.y i v := by omega
  have cap := (interval j.s r p.run.passage.room).2.2.1
  have size := (stages j.s).1
  have row : Cycle.Legal.OnRow (rowRail d) := by
    have := Bool.toNat_le d
    unfold Legal.OnRow Adj.rowRail Slot.flag;omega
  exact (rowFromJob (Ribbon.receiver305 g) j p.run.passage on row (p.margin d i on)
    (slotAfter j.s r d) obs.1.1 earlier atBoot.ends ahead (by
      change heightAt j e.y i (p.run.boot i) + 1 < j.s.process
      rw [atBoot.post];omega)).symm

end Record

namespace Record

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

namespace Record
variable (p : Record e r)

theorem deck : Serving.Deck j e.y p.a p.b p.i (WorkBand.threshold j.s r) :=
  ⟨p.run.passage.strip,p.run.passage.room,p.run.passage.time,fun {_} => p.beforeInit _,
    fun {_ _} on lo hi h => p.run.passage.thawed p.beforeInit on lo hi (h.trans le_self_add)⟩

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

theorem corrected (y : Fin 3) (i : Fin (wordLength j.s))
    (range : t ∈ Set.Icc p.a p.b)
    (early : sendAge j.s r ≤ heightAt j e.y i.val t)
    (before : heightAt j e.y i.val t < resetAge j.s r) :
    (Post.memory j e.y i.val t).narrow (argumentAddr y).val =
      Ribbon.normalized ((Ribbon.receiver305 g).headerWidth j.n) (sourceRail y)
        (Serving.snap j e.y p.dates (jobBegin j.s r y)) i := by
  apply sendCorrected (Ribbon.receiver305 g) j p.deck p.complete r y i _ le_rfl range early before
  exact le_self_add.trans (le_self_add.trans le_self_add)

end Record

namespace Record
variable (p : Record e r) (z : Ten.Input j.U.S)

def before (y : Fin 3) :=
  Ribbon.readBand ((Ribbon.receiver305 g).headerWidth j.n) (sourceRail y)
    (Serving.snap j e.y p.dates (jobBegin j.s r y))

theorem words (home : p.home = z.center) (side : ∀ d, z.side d = p.seen d)
    (y : Fin 3) :
    Desk.narrow (Desk.raw (message (Ribbon.receiver305 g).frame j.n z) y.val) =
      Desk.narrow (s:=j.s) (a:=Ribbon.Solo j.s) (p.before y) := by
  fin_cases y
  · have h := Post.enlarged (s:=j.s) (k:=Physical.slots j.s) (z.side false)
    refine h.trans ?_
    rw [side false]
    rfl
  · have h := Post.enlarged (s:=j.s) (k:=Physical.slots j.s) z.center
    refine h.trans ?_
    rw [←home]
    rfl
  have h := Post.enlarged (s:=j.s) (k:=Physical.slots j.s) (z.side true)
  refine h.trans ?_
  rw [side true]
  rfl

theorem supply (home : p.home = z.center) (side : ∀ d, z.side d = p.seen d) :
    bareArguments j e.y p.a p.b r z := by
  intro i _ small w date early late l y
  let q : Fin (wordLength j.s) := ⟨i,Nat.lt_succ_of_le small⟩
  have got := p.corrected y q date early late
  refine got.trans ?_
  have out := p.words z home side y
  change _ = Upper.readBit (Desk.narrow (Desk.raw (message (Ribbon.receiver305 g).frame j.n z) y.val)) q.val
  rw [out]
  symm
  exact dite_eq_left q.isLt

end Record

namespace Record
variable (p : Record e r)

/-- The three raw copies of one adjacency tag, at the resets of this pass. -/
def tagAt (d : Bool) (i : ℕ) : Bool := (Post.memory j e.y i (p.run.boot i)).narrow (rowRail d)

def pin (d : Bool) : Bool :=
  Live.majority (p.tagAt d (RelayVote.left j.s.Q)) (p.tagAt d (RelayVote.mid j.s.Q))
    (p.tagAt d (RelayVote.right j.s.Q))

/-- Everything this pass read: its own home word, both side words, both voted tags. -/
def bare : Ten.Input j.U.S := ⟨p.home,p.seen,p.pin⟩

/-- The color address shows the physical color of the row. -/
def arg : Ten.Input j.U.S := Upper.dress (rowHue j e.y p.a) p.bare

theorem tags (on : i < j.s.Q) (d : Bool) : receivesAt j e.y p.a p.b i r d (p.pin d) := by
  intro u t lu last act before _
  rw [endEq] at before
  have visit : u ∈ Set.Icc p.a p.b := ⟨lu.le,act.before.le.trans last⟩
  obtain ⟨l,m,x,hl,hm,hx,same⟩ := Adj.physical (Adj.rails d) p.run.passage (p.margin d)
    (Adj.install (Ribbon.receiver305 g) j d p.run.passage) i on u visit before
  obtain ⟨l₀,m₀,x₀⟩ := Adj.locations (s:=j.s)
  have size := (stages j.s).1
  have getL := p.same d l₀ (by omega) (by omega) hl
  have getM := p.same d m₀ (by omega) (by omega) hm
  have getR := p.same d x₀ (by omega) (by omega) hx
  unfold Adj.tag at getL getM getR
  rw [getL,getM,getR] at same
  exact same

theorem feeds : Feeds j e.y p.a p.b r p.arg := by
  have bound : (links j).base + 3*(links j).word < j.s.Q :=
    (cost (sized (Ribbon.receiver305 g)) j.n p.arg).1
  have lew : (links j).word ≤ (links j).base+3*(links j).word := by omega
  apply inletAt (Ribbon.receiver305 g) j p.run.passage p.beforeInit
    (dressed (Ribbon.receiver305 g) j p.run.passage p.beforeInit (lew.trans bound.le) (p.supply p.bare rfl fun _ => rfl)
      (p.run.passage.painted (ink_on (Ribbon.receiver305 g) j)) fun d => p.tags (ink_on (Ribbon.receiver305 g) j) d)
  intro d i hit
  exact p.tags (lt_of_lt_of_le hit (lew.trans bound.le)) d

end Record

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Any

#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Any.Record.feeds
