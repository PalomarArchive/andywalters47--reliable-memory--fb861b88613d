module

public import Gacs.Paper.Frontier.ReceiptDatePrice
public import Gacs.Paper.Frontier.ReceiptLeaseClock

/-! §18.1. Recover the full prior-date requirement on actual installed calls, with no bound on old times. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access Live.Parity Live.Parity.Height
open Fourteen Fifteen Seventeen Stage Stage.Ballot Stage.Pending
open Loading Loading.Post Caller.Field ClearLine Reserve Reserve.Mouth

namespace Freshness
set_option maxRecDepth 3000

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
  {δ : ℝ} (j : Stage a.design δ)
  {o : ℤ} {k : Bool} {f : Live.Field} {lo hi beginAt anchor cut start finish : Time}
  {n head pivot : ℕ} {ink : Ribbon.Ink}
  (b : Stretch j o lo hi pivot)
  (path : Passage a j o lo k n start finish head beginAt anchor cut ink)
  (last : cut ≤ hi)
local notation "Src" => ClearLine.indices a j (Post.body j o (!k)) k
local notation "Dst" => ClearLine.indices a j o k
local notation "Stop" => settledBy j.s beginAt

variable (prior : Prior a j o k f beginAt cut)
include b path last prior

end Freshness

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime


