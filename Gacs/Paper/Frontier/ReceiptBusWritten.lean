module

public import Gacs.Paper.Frontier.ReceiptBusCompute
public import Gacs.Paper.Frontier.ReceiptLink

/-! §§18.1 and 19.1–7. A literal member before Process emits both link bits by exactly the physical send order. This includes the decoder, encoder, tally and Hold windows. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Live.Parity Live.Parity.Pulse Live.Parity.Pulse.BusRun
open Live.Desk
namespace Reserve.Bus
variable {v : Visit} {s : Level} {k r : ℕ}

open Live.Mail Loading.Post

def registerAt (q l h : Bool) := Slot.box (Slot.link q l false) h

end Reserve.Bus

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

