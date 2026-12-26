module

public import Gacs.Paper.Frontier.ReceiptTransitSource

/-! §18.1. Exclude an earlier matching stamp ahead by checking only past occupancy and the early row including in-flight calls. No assumption on other addresses, previous values, competing stamps or post timings is needed. -/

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

variable {p : Token} {seed : Time}
    (start : seedSafe a j fromRow intoRow k f lo hi)
    (paid : lo ≤ seed) (depth : lo = 0 ∨ lo+j.s.high ≤ seed)
    (prior : ∀ y, p.home < y → ∀ d ∈ Set.Icc lo seed,
      journal a j fromRow intoRow k f d y ≠ some p)
    (alone : ∀ d ∈ Set.Ico lo w, journal a j fromRow intoRow k f d p.home ≠ some p)
include start paid depth prior alone

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

