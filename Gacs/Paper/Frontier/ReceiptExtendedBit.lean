module

public import Gacs.Paper.Frontier.ReceiptExtendedGoal

/-! Follow one stopped receiver all the way to its effective sender digit.
The send date need not equal the sender's capture or the date for doom. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime.Floor
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot Stage.Pending Loading Loading.Post Reserve Reserve.Mouth Channel
set_option maxRecDepth 3800
set_option maxHeartbeats 1700000
variable (g : Goal) (j : Stage (Assembly.receiver.design g) g.val) (e : j.Task)

variable {hi cut : Time} {read : ℕ → Time} {src : ℤ} {c v : Time} {d : Bool}
local notation "a₀" => Ribbon.receiver305 g

variable (b : Stretch j e.x (seedAt j.s e.u) hi (j.s.Q/2))
    (paid : lateBlock g j e hi cut)
    (closed : ∀ i, Preserve.watched j i → (Post.memory j e.x i cut).latch.receiving = false)
    (acts : crossings g j e hi cut read) (data : PacketBand g j e read src c d)
    (current : currentWord j.r j.h src c v)
include b paid closed acts data current

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime.Floor
