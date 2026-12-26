module

public import Gacs.Paper.Frontier.ShelterKeptGoal

/-! §§19.4–5. The exact and error-corrected cases use the same
physical input lanes of the utility job, with their staggered dates. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading Loading.Adj
set_option maxRecDepth 3800
set_option maxHeartbeats 1600000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}



open Caller.Field Live.Parity.Height Live.Recover




open MailTime MailTime.Preserve


theorem Record.digit (p : Record e r) {lane : Bool} (hit : Post.uses j.s i lane)
    (holds : p.holdsDigit i lane) :
    Serving.snap j e.x p.dates (jobBegin j.s r 1) i (Slot.box Slot.util lane) =
      scanAt (Ribbon.receiver305 g) j e.x e.u i (Slot.box Slot.util lane) := by
  let A := Ribbon.receiver305 g
  have on := Post.fits A.scale hit
  have own : Live.Parity.Pulse.own (Slot.box Slot.util lane) := railOwned 1 lane
  rw [Serving.snap,ite_eq_left own]
  exact holds.trans (Caller.link A.frame j.n (block j.s j.L j.h e.x e.u) i on _).symm

#print axioms kept
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
