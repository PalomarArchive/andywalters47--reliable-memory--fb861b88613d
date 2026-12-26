module

public import Gacs.Paper.Frontier.ReceiptReverseCost
public import Gacs.Paper.Frontier.ReceiptLeaseClock

/-! §18.1. Reach the actual addressed read on a running active channel from only past date bounds, two clock inequalities, both files and order at observers. The channel need not be empty at entry. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
  {δ : ℝ} (j : Stage a.design δ) {x y : ℤ} {w u v t lo hi : Time} {k l : Bool} {f : Live.Field}

open Live.Mail Live.Mail.Drain
namespace ClearLine
variable {fromRow intoRow : ℕ → ℤ} {i : ℤ} {n : ℕ}

local notation "Cells" => physical j.s fromRow intoRow
local notation "J" => journal a j fromRow intoRow k f
local notation "X" => sight a j

variable (route : Route a j fromRow intoRow k f lo hi)
include route

variable {seed base : Time}
    (safety : seedSafe a j fromRow intoRow k f lo hi)
    (initial : lo+j.s.high ≤ seed) (before : seed ≤ base)
    (climb : Advances a j fromRow lo base hi)
    (prompt : ∀ x, MemberRun j.A x lo hi → Quick j.A x lo hi)
    (last : offerBy j.s base ≤ hi)
include safety initial before climb prompt last

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime


