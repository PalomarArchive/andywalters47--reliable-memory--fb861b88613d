module

public import Gacs.Paper.Frontier.ReceiptHopLength

/-! Local activation extension. Only the first sender has to wake at the indicated age, and earlier postings are allowed.  §18.1. First-address physical delivery, including the reflected case. The address, stamp and old bank selected by Get-side are real. In particular the sender may issue other letters concurrently. No claim here about repeated delivery or when the guard freezes. -/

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

open Live.Mail
variable {loc : ℕ → ℤ} {i n : ℕ} {seed : Time}

variable {wake : Time}

variable {dst : ℕ → ℤ} (act : Prepared a j loc k f lo seed hi)
    (row : ReadyRow a j dst k f lo seed hi) (r : Seam a j (loc i) (dst 0) lo hi k)
include act row r

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime



