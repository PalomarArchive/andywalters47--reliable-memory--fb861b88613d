module

public import Gacs.Paper.Frontier.DuetFrom

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {z : Record e 0} {p : Record e r}

/-- For a surviving pitch, compare the physical symbol at the end
of the votes to the symbol at any later selected job. -/
theorem intact (first : fitsSix e s 0 z) (next : fitsSix e s r p)
    (run : Curtain.carries (completed e).window i z.a s.summit)
    (site : i < j.s.Q) (y : Fin 3) (lane : Bool) :
    Serving.snap j e.x p.dates (jobBegin j.s r y) i (Slot.box (sourceRail y) lane) =
    Serving.snap j e.x z.dates (Warp.ready (localVisit j.s 0)) i (Slot.box (sourceRail y) lane) := by
  obtain ⟨start,hot,early⟩ := beginAt z site
  have hold := fromZero first next y site
  obtain ⟨date,_,_,last⟩ := reading p y site
  have late : p.b < s.summit := next.2.2.1.trans_lt (s.compute r).right.hi
  have inside : Pulse.own (Slot.box (sourceRail y) lane) :=
    Or.inl (Legal.railLow (sourceFit y) lane)
  simp only [Serving.snap,ite_eq_left inside]
  have full : members j.r j.h e.x z.a :=
    z.deck.strip.rows z.a ⟨le_rfl,z.within.2.1.le⟩
  have before := date.2.trans late.le
  refine retained y lane hold site (run.1.during start.1 hold before) ?_
  intro t atT
  have pos := Curtain.atPitch (Gap15.affordable z.deck.room) run full site
    ⟨start.1.trans atT.1,atT.2.trans before⟩
  have bottom := Curtain.clock run hot atT.1 (atT.2.trans before)
  have top := Curtain.clock run (hot.trans atT.1) atT.2 before
  exact ⟨early.ge.trans bottom,lt_of_le_of_lt (Nat.add_le_add_right top _) last,pos⟩

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

