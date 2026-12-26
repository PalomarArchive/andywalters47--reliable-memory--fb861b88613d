module

public import Gacs.Paper.Frontier.ReceiptFirstArrival

/-! §18.1. A front post crosses in at most two upper dwells on both signs of a real, tested seam. The initial empty slot and one-dwell silence are conditions *before* the crossing. Unsettled or repeated labels require separate arguments. -/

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
