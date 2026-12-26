module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.ReceiptRenewCalendar
public import Gacs.Paper.Frontier.WorkBandLocalExchange

/-! §§19.12,20.2. Extend the actual work-to-finish consequence by a ready-to-listen latch on the surviving branch at every pitch, already at the seed date of the following work window. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot

open Live.Desk Loading Caller
namespace Reopen
open scoped Control
variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Stage.Pending
end Reopen

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
