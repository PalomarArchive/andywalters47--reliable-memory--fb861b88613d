module

public import Gacs.Paper.Frontier.ReceiptTransitEnd

/-! §§18.1, 19.4. Actual physical travel from a newly stamped item to its terminal address, or a concrete conflicting old pair at an observation in the travel window. Pending inputs into that window still refer to covered physical calls. -/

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

variable {p : Token}
    (start : seedSafe a j fromRow intoRow k f lo hi)
    (born : lo = 0 ∨ lo+j.s.high ≤ w)
    (room : w+17*(j.s.Q:Time)*j.s.high ≤ hi)
    (launch : Launch j.A (physical j.s fromRow intoRow) (probe a j k f) w p)
include start born room launch

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

