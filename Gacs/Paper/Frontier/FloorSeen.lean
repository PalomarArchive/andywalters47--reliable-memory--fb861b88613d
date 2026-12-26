module

public import Gacs.Paper.Frontier.ReceiptQuickCase
public import Gacs.Paper.Frontier.ReceiptRack
public import Gacs.Paper.Frontier.EarlyStep
public import Gacs.Paper.Frontier.WorkBandPaidReader

/-! §§18–21. Successive physical taps in a live member column.
Only the struck case needs a separate observation argument, and
even there only for taps serving a real member on this path. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot Stage.Pending Loading Loading.Post

variable (g : Goal) (j : Stage (Assembly.receiver.design g) g.val)

def seen : Prop :=
  ∀ x lo hi, MemberRun j.A x lo hi → Quick j.A x lo hi

/-- At level zero the integer-time grid gives this directly. -/
theorem floorSeen (zero : j.n = 0) : seen g j :=
  fun _ _ _ life => baseQuick (Ribbon.receiver305 g) j life zero

def repairReads : Prop :=
  ∀ ok x lo hi, MemberRun (j.riseAfter ok).A x lo hi → islandReads g j x lo hi

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
