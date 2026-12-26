module

public import Gacs.Paper.Frontier.ReceiptDrainConflict

/-! §18.1. In-flight traffic can remain on the disabled route past 17QH only at the cost of a concrete neighboring-label conflict. Applies to any of the five fields, including the reverse route. -/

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

variable {cut finish : Time}
    (start : seedSafe a j fromRow intoRow k f lo hi)
    (after : lo ≤ cut) (beforeEnd : finish ≤ hi)
    (closed : ∀ n, n < j.s.Q → ∀ u ∈ Set.Icc cut finish, j.s.growing ≤ ageAt j (fromRow n) u)
include start after beforeEnd closed

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

