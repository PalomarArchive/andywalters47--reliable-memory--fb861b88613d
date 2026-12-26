module

public import Gacs.Paper.Frontier.BankClock

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading
open Eleven Twelve Gacs.Paper.Uniform Live Live.Desk
variable {s : Level}
def localVisit (s : Level) (i : ℕ) : Visit := ⟨s,i,305⟩

theorem paid (i : ℕ) (room : 400000000 ≤ s.plan.R) :
    calendarFee (localVisit s i).setup ≤ s.plan.R :=
  le_trans (show calendarFee 305 ≤ 400000000 by decide) room

end Gacs.Paper.Frontier.WorkBand.Loading
