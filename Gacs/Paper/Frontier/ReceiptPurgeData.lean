module

public import Gacs.Paper.Frontier.ReceiptPurgePrior

/-! §18.1. The link carrying a recent label for address n also carries the indicated source bit. No assumption on an old ink bit or old data registers enters this induction. -/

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

open Reserve.Bus Caller.Field Loading.Post
local notation "Bank" => Caller.bank a.frame j.n

def hasBit (k h v : Bool) (i : ℤ) (z : j.L.S) (_ : Token) :=
  (Bank z).narrow (registerAt k (land j.s i) h) = v

def inTime (fromRow intoRow : ℕ → ℤ) (base hi : Time) :=
  ∀ i, within j.s i → ∀ u ∈ Set.Icc base hi,
    ageAt j (physical j.s fromRow intoRow i) u < j.s.process

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

