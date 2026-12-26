module

public import Gacs.Paper.Frontier.ReceiptPurgePeer
public import Gacs.Paper.Frontier.ReceiptTransitEnd

/-! §18.1. The bank selected by the label and the bank read for the bit have the same predecessor, also at the inter-colony edge and the first receiver. -/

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

variable (route : Route a j fromRow intoRow k .util lo hi)
  (on : n < j.s.Q) (low : lo ≤ u) (last : t ≤ hi)
  (call : PhysicalRead j.A (pathAt fromRow intoRow l n) u t)
include route on low last call

end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

