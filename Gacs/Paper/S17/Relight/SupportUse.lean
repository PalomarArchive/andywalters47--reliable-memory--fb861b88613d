module

public import Gacs.Paper.S17.Relight.SupportSource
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

/-! §17.2. A stable occupancy pattern pays all inherited rear links. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}


namespace Support
variable {r : Rims j.s} {u : Time} {n : ℕ}


/-- In turn zero the entire backing is exterior. At any other
turn one earlier non-purging observation pays for the full rear
at every date in the turn. No seam hypothesis enters this step. -/
theorem Fixed.inherited (h : Fixed j x r a b) (f : funded j.s)
    (room : rounds j.A a r.length ≤ b) : j.inherited x r a b := by
  intro k turn live missing t early last n lt small _ _ _
  have stop := last.trans ((earlier _ _ turn).trans room)
  exact h.chain f turn stop (h.source f turn (Nat.zero_lt_of_lt lt) live missing early stop) small
end Support

namespace RecoveryWindow
variable {e : j.RecoveryWindow}

/-- Convert physical observations into the stationary situation.
The aperture itself may still contain foreign or vacant pitches. -/
theorem fixedBand {u : Time} {r : Rims j.s} (q : e.Urgent i v a b)
    (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (later : v+45490*j.s.high ≤ u) (last : j.warmEnd u r ≤ v+60000000*j.s.high)
    (seen : e.planted r a (j.warmEnd u r))
    (stay : Retained j.A e.y (purged j.A u) (j.warmEnd u r))
    (stable : ¬e.arrival r (purged j.A u) (j.warmEnd u r)) :
    Support.Fixed j e.y r (purged j.A u) (j.warmEnd u r) := by
  have date : v ≤ u := le_self_add.trans later
  have lo : a ≤ purged j.A u := le_self_add.trans
    (q.land.near.le.trans (q.land.drySide.le.trans (date.trans le_self_add)))
  have room : rounds j.A (purged j.A u) r.length ≤ j.warmEnd u r :=
    after_rounds.trans le_self_add
  have price : purged j.A u ≤ j.warmEnd u r := le_self_add.trans room
  have ext (k) (on : k < j.s.Q) (out : k < r.L ∨ r.R ≤ k) :=
    (seen k ⟨on,out⟩ _ ⟨lo,price⟩).1
  refine ⟨price,watch_attempt q.hit q.room date last,stay,ext,?_,q.paid_age f init big later last⟩
  intro k on t period here
  by_cases out : k < r.L ∨ r.R ≤ k
  · exact ext _ on out
  rcases period.1.eq_or_lt with eq|earlier
  · rwa [eq]
  exact Classical.byContradiction fun missing => stable
    ⟨k,by omega,by omega,missing,t,⟨earlier,period.2⟩,here⟩

/-- Establish the earlier-member test from an unchanged set of
members, allowing arbitrary evolving counters and clocks. -/
theorem backed : SupportGoal := by
  intro p d j e i v a b u r q f init big lane later last seen stay stable
  have fixed := fixedBand q f init big later last seen stay stable
  exact fixed.inherited f (after_rounds.trans le_self_add)

end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
