module

public import Gacs.Paper.Frontier.ReceiptHop
public import Gacs.Paper.Frontier.ReceiptBroke

/-! §18.1. A physical switch cannot overwrite a stamp before its neighbor has responded, regardless of both update phases. -/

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

variable {z : Live.Stamp} {m : ℕ} (line : File a j loc k lo hi)
    (on : i+1 < j.s.Q)
include line on

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
