module

public import Wait.Bound
public import Wait.RowFlag

/-! CLAUDE_1, 23 December 2026. §§19, 20.2. The bound `waitTrace` is used for, with nothing left to assume. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter
noncomputable section
variable {g : Goal} {j : MachineStage g}

/-- **The wait.** -/
theorem wait_closed (init : j.startBirth) (e : j.Pending) (h : WorkBand.account g j e) :
    e.v+6*j.s.high < e.u+j.s.next.high :=
  wait_bound init e h fun _ _ _ _ _ _ s => Duet.Any.tags_stay s

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.wait_closed
