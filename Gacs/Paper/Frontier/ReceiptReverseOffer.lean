module

public import Gacs.Paper.Frontier.ReceiptReverseDates
public import Gacs.Paper.Frontier.ReceiptReverseNew
public import Gacs.Paper.Frontier.ReceiptTransitAll

/-! §§18.1 and 19.4. Recover the actual posted value of each stamp field from its own register call, and give a true addressed offer with that age and flag at the receiver. -/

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

variable {seed base : Time} {p : Token}
    (safety : seedSafe a j fromRow intoRow k f lo hi)
include safety

def dated (j : Stage a.design δ) (fromRow intoRow : ℕ → ℤ) (k : Bool) (f : Live.Field)
    (lo seed base : Time) (n : ℕ) :=
  ∀ y, (n:ℤ) ≤ y → ∀ t ∈ Set.Icc lo seed, ∀ p,
    journal a j fromRow intoRow k f t y = some p → p.home = n →
      p.time ≤ ageAt j (fromRow n) base

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

