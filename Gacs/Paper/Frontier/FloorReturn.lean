module

public import Gacs.Paper.Frontier.ReceiptPreserveCommon
public import Gacs.Paper.Frontier.WorkBandAllJobs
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

/-- Every surviving clean period reopens all the receiving latches at
the next seed, even if no two-sided logical date has yet been proved. -/
def ReturnGoal : Prop :=
  ∀ g (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ e : j.Task, e.clearWork →
    decoded j.r j.h e.x e.v = j.U.L.vacancy.vac ∨
      (Entry j e.x e.v ∧ Reopen.PreparedAt (Ribbon.receiver305 g) j e.x (seedAt j.s e.v))

/-- For any subsequent task at this address and date, both setup
and the time of the receiving test follow from the preceding clear work.
No neighbour or gate compatibility is assumed. -/
def SuccessorGoal : Prop :=
  ∀ g (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ e f : j.Task, e.clearWork → e.x = f.x → e.v = f.u →
    Reopen.PreparedAt (Ribbon.receiver305 g) j f.x (seedAt j.s f.u) ∧
    ∀ hi, Stretch j f.x (seedAt j.s f.u) hi (j.s.Q/2) →
      ∀ n, Live.margin j.s ≤ n → n+4*j.s.Q ≤ j.s.compute →
        ∃ cut, Reserve.Mouth.Calendar j f.x (seedAt j.s f.u) hi n cut ∧
          ∀ i, i < j.s.Q → heightAt j f.x i cut ≤ n+3*j.s.Q+1

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime.Floor
