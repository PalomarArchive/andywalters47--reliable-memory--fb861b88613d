module

public import Gacs.Paper.Frontier.ReceiptChannelTriggerPin

/-! §19.4. The old physical date, without an assumed gate. The test call is admissible on both sides, with a possibly different route at any earlier stop. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen Stage Stage.Ballot Stage.Pending
open Live.Mail Live.Mail.Drain ClearLine
open Loading Loading.Post Reserve Reserve.Mouth Caller.Field
namespace Channel
set_option maxRecDepth 3200
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
  {δ : ℝ} {j : Stage a.design δ} {o : ℤ} {lo hi cut u v t w : Time}
  {i n pivot : ℕ} {d adj : Bool} {ink : Ribbon.Ink} {p : MapAt}
  (strip : Stretch j o lo hi pivot) (on : i < j.s.Q)
  (cal : Agenda j o lo hi n cut) (supply : Supply a j o lo hi cut n p)
  (watch : Preserve.watched j i)
include strip on

include cal supply watch

end Channel

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

