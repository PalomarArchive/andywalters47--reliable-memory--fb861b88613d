module

public import Gacs.Paper.Frontier.ReceiptSpoolLedger

/-! §18.1. Simultaneous end switches inherit the permissions from their actual starts. A call still in flight at this date keeps both edge permissions. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen Stage Stage.Ballot
open Live.Mail Live.Mail.Drain ClearLine
namespace Spool
open Mark
set_option maxRecDepth 3200
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
  {δ : ℝ} (j : Stage a.design δ)
  {src dst : ℕ → ℤ} {k l : Bool} {f : Live.Field} {lo hi u t : Time} {n : ℕ} {i : ℤ} {r : ℤ → Mark}
local notation "Cells" => ClearLine.physical j.s src dst
local notation "J" => journal a j src dst k f
local notation "X" => sight a j

variable (route : Route a j src dst k f lo hi)
  (seed : seedSafe a j src dst k f lo hi)
  (price : LeadPrice a j src dst k f lo hi)


variable (entry : Inlet a j src dst k f lo hi)
include route seed price entry

end Spool

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

