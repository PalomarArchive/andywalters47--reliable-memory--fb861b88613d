module

public import Gacs.Paper.Frontier.ReceiptOne
public import Gacs.Paper.S19.CoveredDates

/-! §§19.5 and 20.7. A pair of individually dated observations.
A later observation can certify an earlier input. For an occupied donor
the lower endpoint bounds its stored capture, not its last row stamp. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime.Floor
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot Stage.Pending Loading Loading.Post

variable (g : Goal) (j : Stage (Assembly.receiver.design g) g.val)

variable (e : j.Task)

/-- Physical evidence for moving one report back. A nearby occupied
donor may be separated from the receiver by a gap. Silence requires
the exclusion of visible neighbours throughout the claimed interval. -/
def HistoryOf (d : Bool) (a b : Time) :=
  (∃ y v c, Ten.nearSide j.s.next.B e.x d y ∧
    j.U.L.present (decoded j.r j.h y b) ∧
    last j.r j.h y v b ∧ currentWord j.r j.h y c v ∧ c ≤ a) ∨
  (∀ t ∈ Set.Icc a b, ∀ y, Ten.nearSide j.s.next.B e.x d y →
    ¬seenLetter j.U.L (decoded j.r j.h y t))

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime.Floor
