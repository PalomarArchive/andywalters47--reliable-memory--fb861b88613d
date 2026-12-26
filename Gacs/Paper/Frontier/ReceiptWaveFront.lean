module

public import Gacs.Paper.Frontier.ReceiptWaveInterior

/-! §18.1. The same two-dwell guarantee at the leading edge needs only an empty landing position at the earlier seed time. It may receive other traffic in the interim only if the previously silent source did send. -/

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

variable (q : Quiet a j loc k f lo seed hi)
include q

variable (launch : Opened a j loc k f lo seed hi i w)
    (r : Seam a j (loc i) y lo hi k)
    (blank : box a j (j.h y seed) k true f = none)
include launch r blank

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
