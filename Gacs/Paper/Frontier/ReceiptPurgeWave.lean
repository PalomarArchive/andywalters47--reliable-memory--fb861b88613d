module

public import Gacs.Paper.Frontier.ReceiptPurgeStep

/-! §18.1. Freshness propagates by a spatial induction from the first arrival at each link, then from old reads at that link. Ordinary operation may drop, duplicate, or interleave labels. Older data cannot return behind this arrival for the same target. -/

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

variable {property : ℤ → j.L.S → Token → Prop}
    (route : Route a j fromRow intoRow k f lo hi)
    (guarded : Drives a j fromRow intoRow k f lo hi n base property)
include route guarded

local notation "Sound" => Covered a j fromRow intoRow k f n property
variable (start : seedSafe a j fromRow intoRow k f lo hi)
    (history : dated a j fromRow intoRow k f lo (lo+j.s.high) base n)
    (clock : Interval a j fromRow lo hi)
    (bound : n < j.s.Q) (last : base ≤ hi)
    (home : p.home = n) (young : ageAt j (fromRow n) base < p.time)
include start history clock bound last home young

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

