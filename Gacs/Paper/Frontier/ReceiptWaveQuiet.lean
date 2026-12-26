module

public import Gacs.Paper.Frontier.ReceiptWaveTrigger
public import Gacs.Paper.Frontier.ReceiptFirstArrival

/-! §18.1. Source discipline before a new release. A column with a quiet predecessor can only hold its own posts. The trailing-edge condition is kept distinct from any claim about unrelated mail or the receiving lane. -/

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

structure Quiet (loc : ℕ → ℤ) (k : Bool) (f : Live.Field) (lo seed hi : Time) : Prop where
  line : File a j loc k lo hi
  window : lo+j.s.high ≤ seed
  clear : ∀ i, i < j.s.Q → ∀ t ∈ Set.Icc lo seed, sentAt a j loc k f i t = none
  tail : emptyBack a j loc k f lo hi
  credit : creditLine a j loc k f lo hi

variable (q : Quiet a j loc k f lo seed hi)

include q

theorem noRear (on : i < j.s.Q) (left : lo ≤ u) (right : t ≤ hi)
    (read : PhysicalRead j.A (loc i) u t)
    (prev : ∀ n < i, sentAt a j loc k f n u = none) :
    (Live.incoming j.s (sight a j (loc i) u) k false f).letter = none := by
  cases i with
  | zero => exact q.tail u ⟨left,read.before.le.trans right⟩
  | succ n => exact (beforeEdge a j q.line on left right read).trans (prev n (by omega))

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
