module

public import Ports.Closed
public import Window24
public import Arm24

/-! commonLatch on the joint tree, 24 Dec. **The field `commonLatch` in the direct form, without hypotheses.**
`Leaves.commonLatch : ∀ g j, j.startBirth → MailTime.seen g j → MailTime.Window g j`.
The receiver's rule and the mail for one sample at one cell are CLAUDE_1's (`rule_holds`, `single_holds`);
the arm for a clear task is `filled_clear`; the rest is the clear chain of this folder (`direct_clear`). -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
open Gacs.Paper.Uniform Live
open Stage

/-- **`commonLatch`.** -/
theorem common_latch : ∀ g (j : Stage (Assembly.receiver.design g) g.val),
    j.startBirth → MailTime.seen g j → MailTime.Window g j :=
  Deposit.direct_clear (fun _ j _ => rule_holds j) (fun _ j _ => single_holds j) (fun g j _ => filled_clear g j)

end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.common_latch
