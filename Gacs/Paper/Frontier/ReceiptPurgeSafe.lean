module

public import Gacs.Paper.Frontier.ReceiptPurgeWave

/-! §§18.1 and 19.4. On a window of safe source ages, all tokens issued at this address carry safe ages even before the terminal latch tests presence. -/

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


variable {p : Token} {base : Time}

def markedSafe (_ : ℤ) (_ : j.L.S) (p : Token) := Live.safe j.s (some p.time) = true

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime


