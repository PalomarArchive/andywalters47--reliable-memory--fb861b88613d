module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.Bridge
public import Gacs.Paper.Frontier.ReceiptStopped
public import Gacs.Paper.Frontier.ReceiptMoment
public import Gacs.Paper.Frontier.WorkBandDecodeSlot
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead
public import Finish.Opening

/-! §§18–20.7. A single compatible local latch history on each side, even with different sample dates. The commonOn logical date lies early enough for the same observation bound at the next level. There is no log, first-safe-trial, or exact-codeword requirement. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot Stage.Pending Loading Loading.Post

variable (goal : Goal) (j : Stage (Assembly.receiver.design goal) goal.val)
  (e : j.Task) {hi t : Time}

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

