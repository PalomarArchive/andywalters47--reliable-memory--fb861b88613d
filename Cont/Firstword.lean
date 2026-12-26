module

public import Cont.Ink

/-! **The first letter of a new upper cell.** It is there, and it is dormant. So it does not bid. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section
variable {g : Goal}

/-- The row at c reads as the letter of a newborn upper cell: it is there and dormant. -/
def firstWord (j : Stage (Assembly.receiver.design g) g.val) (z : ℤ) (c : Time) : Prop :=
  j.U.L.present (fromRow j.r j.h z c) ∧ fromRow j.r j.h z c ∈ j.U.L.latent

end
end Gacs.Paper.SteadyBirth
