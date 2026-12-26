module

public import Gacs.Paper.Time19.ChaseGoal
public import Gacs.Paper.Time19.TaskGoal

/-! §21.11. A seed occupant has a first occupation. Use the
existing early-birth induction if this is within one upper dwell.
A newly activated germ either has size one or copies a bid from an
earlier positive germ on an adjacent pitch. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Lift21
open scoped Classical Control
noncomputable section

def EarlyGerm : Prop := Seeded → First

end
end Gacs.Paper.Frontier.Time19.Chase
