module

public import Gacs.Paper.Frontier.ReceiptReverseRepost
public import Gacs.Paper.Frontier.ReceiptTransitLit

/-! §18.1. Bind posting time and orientation to actual physical reads of the corrected receiver. Clock monotonicity is local to the chosen active interval. -/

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

def timer (j : Stage a.design δ) (fromRow : ℕ → ℤ) (i : ℤ) (t : Time) :=
  ageAt j (fromRow i.toNat) t

structure Interval (j : Stage a.design δ) (fromRow : ℕ → ℤ) (lo hi : Time) : Prop where
  active : ∀ n, n < j.s.Q → ∀ t ∈ Set.Icc lo hi, ageAt j (fromRow n) t < j.s.growing
  gradual : ∀ n, n < j.s.Q → ∀ u t, lo ≤ u → u ≤ t → t ≤ hi →
    ageAt j (fromRow n) u ≤ ageAt j (fromRow n) t


local notation "Cells" => physical j.s fromRow intoRow
local notation "J" => journal a j fromRow intoRow k f
local notation "X" => sight a j

variable (route : Route a j fromRow intoRow k f lo hi)
include route

variable (seed : seedSafe a j fromRow intoRow k f lo hi)
include seed

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

