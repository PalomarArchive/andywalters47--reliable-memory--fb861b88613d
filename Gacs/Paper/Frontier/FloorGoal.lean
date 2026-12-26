module

public import Gacs.Paper.Frontier.FloorSeen
public import Gacs.Paper.Frontier.ReceiptOne

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime.Floor
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot Stage.Pending Loading Loading.Post

variable (g : Goal) (j : Stage (Assembly.receiver.design g) g.val)

/-- The entire level-zero instance of the clean cycle, including the return or exit. -/
def Target : Prop :=
  ∀ g (j : Stage (Assembly.receiver.design g) g.val), j.n = 0 →
    Progress j ∧ ∀ e : j.Task, e.clearWork → ∃ out, Run Assembly.receiver g e out


end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime.Floor
