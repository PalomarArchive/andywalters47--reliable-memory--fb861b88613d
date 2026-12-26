module

public import Gacs.Paper.Frontier.DepositGoal
public import Gacs.Paper.Frontier.DepositSplit

/-! §§19–20. The three witnesses are the actual sampled pulse banks,
each combined with the same physical deterministic snapshot. The
final pointwise vote distributes through that fixed bitwise XOR. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
open Eleven Twelve Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Parity Live.Parity.Height RS
open scoped Classical
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1200000


private theorem tally (x : Bool) (f : Fin 3 → Bool) :
    (x ^^ Gacs.Paper.majority f) = Gacs.Paper.majority (fun k => x ^^ f k) := by
  simp only [Gacs.Paper.majority]
  cases x <;> cases f 0 <;> cases f 1 <;> cases f 2 <;> rfl


end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
