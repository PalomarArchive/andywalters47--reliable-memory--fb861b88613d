module

public import Gacs.Paper.Frontier.ReceiptFore
public import Gacs.Paper.Frontier.ReceiptAgeCharge

/-! §18.1. The front post survives until a rear cell has a chance to read it. The claim applies to a physical change of the issuer under the one-dwell prior stamp test, with no synchronous or empty tape assumption. -/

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

variable {z : Live.Stamp} (r : Seam a j x y lo hi k)
include r

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
