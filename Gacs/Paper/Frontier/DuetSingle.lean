module

public import Gacs.Paper.Frontier.DuetSingleGoal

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

/-- One uninterrupted read and re-encode suffices to certify
that physical check bank independently of all adjacent jobs. -/
theorem single : SingleGoal := by
  intro g j o a b c i h v deck obs
  exact Legal.singleCheck (Ribbon.receiver305 g) j deck obs h v le_rfl le_rfl

#print axioms single

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

