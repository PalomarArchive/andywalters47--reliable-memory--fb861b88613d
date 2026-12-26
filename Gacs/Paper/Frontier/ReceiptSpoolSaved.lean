module

public import Gacs.Paper.Frontier.ReceiptSpoolSavedPin

/-! §18–20.7. Stopped bits are the selected word after correction, independently of any proposed observation date. A hidden active side needs no live adjacency latch. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access Live.Parity Live.Parity.Height
open Fourteen Fifteen Seventeen Stage Stage.Ballot Stage.Pending
open Loading Loading.Post Caller.Field Reserve Reserve.Mouth

namespace Spool
set_option maxRecDepth 3200

variable (g : Goal) (j : Stage (Assembly.receiver.design g) g.val) (e : j.Task)

open Preserve
variable {hi cut : Time} {n i : ℕ} {base : Fin 2 → ℕ}
  (w : Bool → j.U.S)
  (b : Stretch j e.x (seedAt j.s e.u) hi (j.s.Q/2))
  (cal : Agenda j e.x (seedAt j.s e.u) hi n cut)
  (ready : Preserve.Ready g j e base)
  (both : ∀ d, Sent g j e hi cut n d (w d))

theorem zeroOff : ¬seenLetter j.U.L (zeroWord g j) :=
  Ribbon.muted (Ribbon.receiver305 g).scale ((Ribbon.receiver305 g).headerWidth j.n) _

end Spool

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
