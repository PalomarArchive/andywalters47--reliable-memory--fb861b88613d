module

public import Gacs.Paper.Frontier.ReceiptHopNext
public import Gacs.Paper.Frontier.ReceiptEntered

/-! §18.1. The first physical read on the receiving side is supported by the actual launch, even when a neighboring call was pending before launch. -/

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

structure Prepared (loc : ℕ → ℤ) (k : Bool) (f : Live.Field) (lo seed hi : Time) : Prop
    extends Quiet a j loc k f lo seed hi where
  quick : ∀ i, i < j.s.Q → Quick j.A (loc i) lo hi

section
variable {z : Live.Stamp} {dst : ℕ → ℤ} (act : Prepared a j loc k f lo seed hi)
    (row : ReadyRow a j dst k f lo seed hi) (r : Seam a j (loc i) (dst 0) lo hi k)
    (launch : Opened a j loc k f lo seed hi i w)
    (initial : sentAt a j loc k f i w = some z)
include act row r launch initial

end

variable {z : Live.Stamp} {dst : ℕ → ℤ} (act : Active a j loc k f lo seed hi)
    (row : ReadyRow a j dst k f lo seed hi) (r : Seam a j (loc i) (dst 0) lo hi k)
    (launch : Opened a j loc k f lo seed hi i w)
    (initial : sentAt a j loc k f i w = some z)
include act row r launch initial

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime


