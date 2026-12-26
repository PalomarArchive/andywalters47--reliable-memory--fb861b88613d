module

public import Gacs.Paper.Frontier.FloorMove

/-! §§19.5 and 20.7. Descend from the two individual observation
dates to the earlier one or the deadline. Exact physical stopping dates
and transmission distances on the two sides may differ. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime.Floor
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot Stage.Pending Loading Loading.Post

variable (g : Goal) (j : Stage (Assembly.receiver.design g) g.val)

variable (e : j.Task) {a q t hi : Time} {d : Bool}

theorem dark (absent : ∀ y, Ten.nearSide j.s.next.B e.x d y →
      ¬seenLetter j.U.L (decoded j.r j.h y t)) :
    ¬seenLetter j.U.L ((momentInput g j e t).side d) := by
  change ¬seenLetter j.U.L (Ten.port j.U.L j.s.next.B (atTime (decoded j.r j.h) t) e.x d).1
  unfold Ten.port
  split
  · rename_i p
    exact absent _ p.choose_spec.2.2.1
  exact fun h => h.1 j.U.L.vacancy.empty

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime.Floor
