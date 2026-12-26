module

public import Wait.QuitGoal
public import Wait.QuitWide

/-! CLAUDE_1 (helper), 23 December 2026. §§19.6–12, 20.2. Proof of `QuitGoal`: two undamaged passes with one
input that orders the upper letter to leave exclude the repeated read. The next capture reads the new vacant
letter from Hold, and that is not the old occupied one. -/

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
open WorkBand.Cycle WorkBand.Cycle.Shelter
open WorkBand.Cycle.Deposit.Charge

/-- **The leave case of the repeated read.** -/
theorem no_quit : QuitGoal := by
  intro g j u v w z q init e h stop s m z₀ _ center gone pass
  have occupied : z₀.center.2.1.kind ≠ .vac := by
    rw [center]; exact h.pair.repeated.active
  have held := quit_wide init h.pair stop h.place h.date h.first h.last s (quit_twin gone pass)
  let a := Ribbon.receiver305 g
  have mark := Caller.event (a.frame.lev j.n) (a.frame.slots j.n) a.frame.program.rules
    (a.frame.args j.n) z₀ occupied
  rw [center] at mark
  exact Caller.wide_failed a j e h.pair.repeated (z:=Any.output z₀ false) mark held

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.no_quit
