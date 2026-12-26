module

public import Passage22.Launch

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Ridge Ridge.Barrier Damage
open Stage.Doom
open Spine Spine.Passage.Chain
variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {a b t v u w h r p q z c l d s E : Time}
    {i k n m : ℕ} {e : j.New}

open Cradle.Glass.Onset (fullHeat bulk grid)
variable {T : Time}

/-- Take the last failed whole grid row. At its successor, the
failed pitch is occupied and has only just crossed the lower threshold. -/
theorem Strip.cross (f : Strip j o d w E)
    (price : w+20000000000*j.s.high ≤ p) (cold : ¬fullHeat j o ⌈p⌉₊)
    (late : p+1 ≤ a) (done : a ≤ E) (last : Onset.peak j o a) :
    ∃ u i, p ≤ u ∧ u ≤ a ∧ Dusk.Bulk j.s i ∧
      8*posAge j (pitch j o i) u ≤ j.s.Q+8000000 ∧
      ∀ t ∈ Set.Icc u a, fullHeat j o t := by
  let P (n : ℕ) := p ≤ (n:Time) ∧ ¬fullHeat j o n
  let m := Nat.findGreatest P ⌊a⌋₊
  have ready : P ⌈p⌉₊ := ⟨Nat.le_ceil _,cold⟩
  have cap : (⌈p⌉₊:Time) ≤ a := (Nat.ceil_lt_add_one zero_le).le.trans late
  have prev : P m := Nat.findGreatest_spec (P:=P) (Nat.le_floor cap) ready
  have lt : m < ⌊a⌋₊ := by
    refine lt_of_le_of_ne (Nat.findGreatest_le (P:=P) _) ?_
    intro eq
    exact prev.2 (eq.symm ▸ (grid j o a).mp last.heat)
  let u := (m:Time)+1
  have ua : u ≤ a := by
    have fit := (Nat.cast_le (α:=Time)).mpr (show m+1 ≤ ⌊a⌋₊ from lt)
    rw [Nat.cast_succ] at fit
    exact fit.trans (Nat.floor_le zero_le)
  have early : p ≤ u := prev.1.trans le_self_add
  have all (t : Time) (date : t ∈ Set.Icc u a) : fullHeat j o t := by
    apply (grid j o t).mpr
    by_contra no
    have mt : m+1 ≤ ⌊t⌋₊ := Nat.le_floor (by rw [Nat.cast_succ];exact date.1)
    have found : P ⌊t⌋₊ := ⟨prev.1.trans (Nat.cast_le.mpr (Nat.le_of_succ_le mt)),no⟩
    exact (Nat.not_succ_le_self m) (mt.trans (Nat.le_findGreatest (Nat.floor_mono date.2) found))
  have missing := prev.2
  unfold fullHeat at missing
  push Not at missing
  obtain ⟨i,inside,lost⟩ := missing
  have first := all u ⟨le_rfl,ua⟩ i inside
  have width : u ≤ (m:Time)+Pace.block j := add_le_add_right (Pace.unitBlock j) _
  obtain ⟨mem,_,mono,step⟩ := Span.localRate f.dry f.warm f.spent f.row (bulk inside)
    (price.trans early) (ua.trans done) first.1 first.2
    m u le_self_add (ua.trans done) width le_self_add width
  have low : ¬j.s.Q ≤ 8*Phase.phase j (pitch j o i) m := fun h => lost ⟨mem,h⟩
  have high := first.2
  change ¬j.s.Q ≤ 8*min (posAge j (pitch j o i) m) (j.s.U-posAge j (pitch j o i) m) at low
  change j.s.Q ≤ 8*min (posAge j (pitch j o i) u) (j.s.U-posAge j (pitch j o i) u) at high
  exact ⟨u,i,early,ua,inside,by omega,all⟩

/-- The first whole warm interval, with its low-side crossing pitch. -/
structure Interval (j : MachineStage g) (o : ℤ) (d w E u a : Time) (i : ℕ) : Prop
    extends Strip j o d w E where
  early : w+20000000000*j.s.high ≤ u
  first : u ≤ a
  inside : Dusk.Bulk j.s i
  low : 8*posAge j (pitch j o i) u ≤ j.s.Q+8000000
  warmAt : ∀ t ∈ Set.Icc u a, fullHeat j o t
  done : a ≤ E
  peakAt : Onset.peak j o a

namespace Interval
variable (f : Interval j o d w E u a i)
include f

theorem lowAge (date : t ∈ Set.Icc u a) (bound : t ≤ u+100000000000000000*j.s.high) :
    5*posAge j (pitch j o i) t ≤ j.s.Q := by
  have site := (bulk f.inside).site
  have safe := Break.pitch_guard f.dry
    (f.toStrip.warm.trans (le_self_add.trans f.early)) (date.2.trans f.done)
  have run : MemberRun j.A (pitch j o i) u t :=
    ⟨j.ground,date.1,fun _ d => (f.warmAt _ ⟨d.1,d.2.trans date.2⟩ i f.inside).1.2,
      safe i site⟩
  have width := Debit.broadWidth j
  have step := j.body_drift run (n:=100000000000000000)
    (by rw [Nat.cast_ofNat];exact bound) (by
      intro r d
      have hot := (f.warmAt r ⟨d.1,d.2.trans date.2⟩ i f.inside).2
      change j.s.Q ≤ 8*min (posAge j (pitch j o i) r) (j.s.U-posAge j (pitch j o i) r) at hot
      change posAge j (pitch j o i) r < j.s.U-1
      omega)
  change posAge j (pitch j o i) t ≤ posAge j (pitch j o i) u +
    2*100000000000000000+2 at step
  have low := f.low
  omega

theorem room : u+100000000000000000*j.s.high ≤ a := by
  by_contra! early
  have low := f.lowAge ⟨f.first,le_rfl⟩ early.le
  have high : Pace.threshold j.s ≤ posAge j (pitch j o i) a :=
    (f.peakAt i f.inside).2.trans (min_le_left _ _)
  have wide := stockWidth j
  unfold Pace.threshold at high
  omega

end Interval
end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
