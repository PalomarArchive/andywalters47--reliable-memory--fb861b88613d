module

public import Gacs.Paper.Frontier.ShelterHomeGoal

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading Loading.Adj
open Caller.Field Live.Parity.Height Live.Recover

set_option maxHeartbeats 1400000
set_option maxRecDepth 4200

/-- At the last protected evaluation the actual setup follows from
the central read. Both neighbor reads came from their own bank. -/
theorem protectedStart : ProtectedStart := by
  intro h g j e wet init run
  let x := decide (skip e run init = 1)
  let p := read e run init x
  let r := alternative (skip e run init) x
  have later : 0 < r.val := (lastPass g e run init).2.1
  have home : p.home = Nineteen.letter j.r.tracks (Nineteen.block j.s j.L j.h e.x e.u) :=
    h g j e wet init r later p.a p.b p.i _ _ p.dates p.within.1 p.within.2.2
      p.dry p.deck p.complete (le_self_add.trans (le_self_add.trans le_self_add)) le_rfl
  exact (feed g e run init x home).2

/-- The full passage has the same central input as its last decoder.
The word is compared only at the addressed data pitches. -/
theorem protectedFull : ProtectedFull := by
  intro h g j e wet init lo hi pivot short stop dry b
  let a := Ribbon.receiver305 g
  let c := moment a j e.x lo hi
  have dates := machineDates a j b
  have home := h g j e wet init 2 (by decide) lo hi pivot _ _ c short stop dry (Serving.fullDeck b)
    dates (jobSpan a j 2 1).1 (jobDates a j b.room 2 1).2.2
  refine Eq.trans ?_ home
  have same := Legal.prior a j b dates 2 1
  refine Eq.trans ?_ same.symm
  symm
  change tied a j e.x lo hi 1 (Serving.snap j e.x (moment a j e.x lo hi) j.s.compute)
  apply tiedRaw.represented
  intro i lane bit
  have on := Post.fits a.scale bit
  rw [Serving.snap,ite_eq_left (railOwned 1 lane)]
  unfold rawAt
  rw [ite_eq_left on]
  rfl

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
