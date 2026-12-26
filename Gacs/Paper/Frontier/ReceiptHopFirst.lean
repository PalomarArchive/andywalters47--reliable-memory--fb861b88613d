module

public import Gacs.Paper.Frontier.ReceiptHopGate

/-! §18.1. First physical arrival with a real source date at the seam. The receiver can switch before the advertised sample. -/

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
