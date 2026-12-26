module

public import Gacs.Paper.Frontier.ReceiptTransitChoice
public import Gacs.Paper.Frontier.ReceiptDrainConflict

/-! §18.1. The active-step relation follows from the installed literal with its real post priority, crossing, stamp retention, and two old-neighbor observations. -/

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

variable (on : n < j.s.Q) (low : lo ≤ u) (last : t ≤ hi)
    (call : PhysicalRead j.A (pathAt fromRow intoRow l n) u t)
include on low last call

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

