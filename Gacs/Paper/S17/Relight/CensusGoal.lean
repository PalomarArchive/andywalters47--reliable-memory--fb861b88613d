module

public import Gacs.Paper.S17.Relight.SpreadUse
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

/-! §17.2. An actual local count suffices for the opening after clearance. -/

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

namespace RecoveryWindow
variable {e : j.RecoveryWindow}



namespace Spread
variable {u w z : Time} {dir : Bool} {n : ℕ}


def start (j : Stage p d) (v : Time) := purged j.A (v+45490*j.s.high)
def last (j : Stage p d) (v : Time) := finish j (start j v) 17 + 2*j.s.high

/-- Before the chosen post-clearance observation, the unstruck
position lost an actual occupant. No charge for a clock discrepancy. -/
def early (e : j.RecoveryWindow) (v a : Time) (k : ℕ) :=
  k < j.s.Q ∧ ¬e.scar k ∧ fell j e.y k a (start j v)

/-- Fourteen distinct unstruck positions, all charged within one
35-pitch interval. The counts are local, not across the colony. -/
def cluster (e : j.RecoveryWindow) (v a : Time) :=
  ∃ n : ℕ, n+35 ≤ j.s.Q ∧
    14 ≤ ((Finset.Ico n (n+35)).filter (early e v a)).card

/-- An actually addressed member is lost after clearance.
It can have been a different kind at every earlier date. -/
def late (e : j.RecoveryWindow) (v : Time) :=
  ∃ k < j.s.Q, ∃ u ∈ Set.Icc (start j v) (last j v),
    here j e.y k u ∧ ∃ w ∈ Set.Ioc u (last j v),
      let y := Seventeen.baseAt j.A e.y k
      switch j.A.h y w ∧ ¬member j.A y w ∧
        ∀ c ∈ Set.Ico u w, member j.A y c

/-- Two true tips, one local early bill or one eventual loss. -/
def exposure (e : j.RecoveryWindow) (v a : Time) :=
  (∃ k < j.s.Q, outer j.s k ∧ (e.scar k ∨ early e v a k)) ∨
    cluster e v a ∨ late e v

/-- §17.2 → GTargets.continuity → relight. The result accepts
early deaths anywhere, including both immediate neighbours of the
island. End loss, at least fourteen early losses near one another,
or a later addressed loss remain to handle. This is a sufficient
bound on one realized history, with no independence hypothesis. -/
def CensusGoal : Prop :=
  ∀ {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow}
    {i : ℕ} {v a b : Time}, e.Urgent i v a b → funded j.s → j.startBirth →
    400000000 ≤ p.plan.R → (∃ k < j.s.Q, e.scar k) →
    ¬exposure e v a → e.lit v
end Spread
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
