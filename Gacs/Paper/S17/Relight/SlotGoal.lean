module

public import Gacs.Paper.S17.Relight.BandForward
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

/-! §17.2. Any actual opportunity during the paid recovery budget discharges the interior call. -/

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



/-- An enclosing band may absorb missing neighbours provided the
whole opening is still within Δ. It need not consist only of hits. -/
structure Lane (e : j.RecoveryWindow) (r : Rims j.s) : Prop where
  l : 45 ≤ r.L
  h : r.R+45 ≤ j.s.Q
  cover : e.contained r

/-- Stronger time interval for MouthGoal, through the last usable
slot. This supplies the exterior in SlotGoal. Its inputs are the same
two physical tests at the two faces through the chosen deadline. -/
def BudgetMouth : Prop :=
  ∀ {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow}
    {i : ℕ} {v a b t : Time} {r : Rims j.s}, e.Urgent i v a b →
    funded j.s → e.Lane r → t ≤ v+60000000*j.s.high →
    e.safeMouth r v a b t → e.planted r a t

/-- Each interval starts at the pre-Purge observation. A slot includes
all 21 transfers, settling, synchronization and two observed dwells. -/
def slot (j : Stage p d) (v : Time) (n : ℕ) :=
  v + 45490*j.s.high + n*(54475*j.s.high)

/-- GTargets.recovery → Frontier.relight. It suffices to exhibit one
service opportunity on one legal band in any of 1,100 sequential
intervals of this same history. No rerun, independence or resetting.
Remaining physical inputs are the five Opportunity clauses jointly
on some interval, or a separate resolution of the ongoing conflict.
A real strike within 45 sites of an end may have no such band. -/
def SlotGoal : Prop :=
  ∀ {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow}
    {i : ℕ} {v a b : Time} {r : Rims j.s} {n : ℕ},
    e.Urgent i v a b → funded j.s → j.startBirth → 400000000 ≤ p.plan.R →
    e.Lane r → n < 1100 → e.Opportunity r a (slot j v n) → e.lit v
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
