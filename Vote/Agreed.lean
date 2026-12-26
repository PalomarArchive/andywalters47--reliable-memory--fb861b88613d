module

public import Vote.Held
public import Vote.Terminal

/-! CLAUDE_1, 22 December 2026. The stored word from the two undamaged passes. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Charge.Any
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Stage Stage.Ballot Stage.Pending Shelter
open scoped Classical Template.Eval
noncomputable section
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val}
  {e : j.RecoveryWindow} {m : Fin 3} {z₀ : Ten.Input j.U.S}

/-- **Two undamaged passes that computed one transition put its whole word in Hold.** -/
theorem agreedHeld (h : Plan e) (both : Agree h z₀ m) :
    ∃ snap scar b, Reading h snap ∧ Covered h scar ∧ inHold h z₀ b snap scar :=
  voteHeld h (twin h both)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Charge.Any

#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Charge.Any.agreedHeld
