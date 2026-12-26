module

public import Gacs.Paper.Frontier.ReceiptQuickLift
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

/-! §20. The real early-read test propagates across one clear floor. Failure at the next level must involve a particular lower task with a single direct island, or one of the explicitly open startup or latch hypotheses. -/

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

variable {x : ℤ} {lo w : Time}

/-- The island hypothesis is local to consecutive switches in this life.
This formulation does not demand an early observation for vacant cells,
new births, or an arbitrary lower history unrelated to the life. -/
def fast (e : j.Task) :=
  ∃ t, e.u < t ∧ t ≤ e.u+j.s.next.low/16 ∧
    Ten.produced j.U.L j.U.Tr (momentInput goal j e t) (decoded j.r j.h e.x e.v)

def islandReads (x : ℤ) (lo hi : Time) :=
  ∀ e : j.Task, e.x = x → lo ≤ e.u → e.v ≤ hi → e.oneIsland →
    Twenty.guarded j.r j.h e.x e.a true → fast goal j e

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

