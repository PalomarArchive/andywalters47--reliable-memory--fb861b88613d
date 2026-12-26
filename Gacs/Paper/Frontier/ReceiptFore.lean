module

public import Gacs.Paper.Frontier.ReceiptAcross

/-! §18.1. A premise on the two slots at and before the first post rules out a premature acknowledgment or disorder at the sender's next early read. Repeated labels are explicitly tested. -/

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

def allows (k : Bool) (z : Live.Stamp) (p : Live.Letter) :=
  ordered k (some z) p = true ∧ p ≠ some (stamped .touching z)

theorem gapAllows (k : Bool) (z : Live.Stamp) : allows k z none :=
  ⟨rfl,by simp⟩

variable {z : Live.Stamp} (r : Seam a j x y lo hi k)
include r

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

