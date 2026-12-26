module

public import Gacs.Paper.S17.Relight.SlotRequest
public import Gacs.Paper.S17.TicketCover

/-! §17.2. One mature contact suffices for a retained pair. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}


namespace Lasting

/-- §17.2 → GTargets.service → relight. A meeting after 41 upper
dwells of continuous membership lasts as long as the two member runs.
The contact may be momentary when first observed. No clean renewal
or neighbor command at the start of the interval is assumed.
Residual inputs for the field are the actual meeting (from depth
behind a donor or synchronization across a seam), both runs, early
birth and boundary coverage. Spoiled bids and end strikes remain. -/
def Target : Prop :=
  ∀ {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {dir : Bool} {a u b : Time},
    funded j.s → MemberRun j.A x a b → MemberRun j.A (near j.A x dir) a b →
    a+41*j.M.P.upper ≤ u → u ≤ b → j.contact x dir u → j.contact x dir b

/-- A prior gap gives the first new meeting a fresh margin. The
marked columns must price both March counters before this contact,
even for a command still in flight at the meeting. -/
def NewContact : Prop :=
  ∀ {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {dir : Bool} {a u b : Time},
    funded j.s → MemberRun j.A x a b → MemberRun j.A (near j.A x dir) a b →
    a+11*j.M.P.upper ≤ u → u ≤ b → (∀ z ∈ Set.Ico a u, ¬j.contact x dir z) →
    j.contact x dir u → j.contact x dir b

end Lasting
end Stage

end
end Gacs.Paper.Frontier
