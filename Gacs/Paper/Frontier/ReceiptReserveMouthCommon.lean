module

public import Gacs.Paper.Frontier.ReceiptReserveMouthJoined

/-! §§18–20.7. Reduce the common read to a single physical test interval and donor-side evidence on each side. There is no assumed successful input sample or synchronized lower transmission. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot

open Stage.Pending Loading
namespace Reserve.Mouth
variable (goal : Goal) (j : Stage (Assembly.receiver.design goal) goal.val)

def Contacts :=
  ∀ e : j.Task, e.clearWork → Twenty.guarded j.r j.h e.x e.a true →
    ∀ hi, Stretch j e.x (seedAt j.s e.u) hi (j.s.Q/2) →
    e.u ≤ hi → seedAt j.s e.u+(lead j.s:Time)*j.s.high ≤ hi → hi ≤ e.v →
    ∃ n cut t, Calendar j e.x (seedAt j.s e.u) hi n cut ∧ soon goal j e t ∧
      ∀ d, Arrivals goal j e hi cut t n d

end Reserve.Mouth

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

