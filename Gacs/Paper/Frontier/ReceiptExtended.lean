module

public import Gacs.Paper.Frontier.ReceiptExtendedBit

/-! Actual adjacency and occupied readback for the extended donor.
Two error intervals cost a codeword, full coverage costs only a capture. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime.Floor
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot Stage.Pending Loading Loading.Post Reserve Reserve.Mouth Channel
set_option maxRecDepth 3800
set_option maxHeartbeats 1700000
variable (g : Goal) (j : Stage (Assembly.receiver.design g) g.val) (e : j.Task)

variable {hi cut : Time} {read : ℕ → Time} {src : ℤ} {c v : Time} {d : Bool}
local notation "a₀" => Ribbon.receiver305 g

private theorem two (w : Fin 3 → Bool) (f : Fin 3) (v : ∀ i, i ≠ f → w i = false) :
    Live.majority (w 0) (w 1) (w 2) = false := by
  fin_cases f
  · simp [Live.majority,v 1 (by decide),v 2 (by decide)]
  · simp [Live.majority,v 0 (by decide),v 2 (by decide)]
  simp [Live.majority,v 0 (by decide),v 1 (by decide)]

#print axioms extended
end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime.Floor
