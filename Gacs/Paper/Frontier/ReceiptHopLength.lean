module

public import Gacs.Paper.Frontier.ReceiptHopFirst

/-! §18.1. Time cost of all physical calls of the foremost address in one direction. No assumption about later sender calls enters the advance. -/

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

def portIn (k : Bool) (f : Live.Field) (n : ℕ) :=
  Live.track k (decide (n ≠ 0)) f

def deliverBy (s : Level) (w : Time) (n : ℕ) :=
  w+((n+1:ℕ):Time)*(2*s.high)

section
variable {z : Live.Stamp} {dst : ℕ → ℤ} (act : Prepared a j loc k f lo seed hi)
    (row : ReadyRow a j dst k f lo seed hi) (r : Seam a j (loc i) (dst 0) lo hi k)
    (launch : Opened a j loc k f lo seed hi i w)
    (initial : sentAt a j loc k f i w = some z)
    (target : (z.target:ℤ) = Live.Mail.place j.s k i)
    (last : i+1 = j.s.Q)
include act row r launch initial target last

end

variable {z : Live.Stamp} {dst : ℕ → ℤ} (act : Active a j loc k f lo seed hi)
    (row : ReadyRow a j dst k f lo seed hi) (r : Seam a j (loc i) (dst 0) lo hi k)
    (launch : Opened a j loc k f lo seed hi i w)
    (initial : sentAt a j loc k f i w = some z)
    (target : (z.target:ℤ) = Live.Mail.place j.s k i)
    (last : i+1 = j.s.Q)
include act row r launch initial target last

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime


