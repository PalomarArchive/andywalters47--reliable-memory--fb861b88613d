module

public import Gacs.Paper.Frontier.ReceiptDrainValid

/-! §18.1. Validity of every observed tag follows from the initial row and any in-flight writes predating the strip. The extra history drops out at the actual time origin. -/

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

def seedSafe (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)) (j : Stage a.design δ)
    (fromRow intoRow : ℕ → ℤ) (k : Bool) (f : Live.Field) (lo hi : Time) :=
  intact a j fromRow intoRow k f lo ∧
    (lo = 0 ∨ ∀ v ∈ Set.Icc lo hi, v < lo+j.s.high → intact a j fromRow intoRow k f v)

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

