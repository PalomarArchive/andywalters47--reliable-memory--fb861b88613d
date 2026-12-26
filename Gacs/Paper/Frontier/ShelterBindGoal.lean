module

public import Gacs.Paper.Frontier.ShelterTime
public import Gacs.Paper.Frontier.CensusUse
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
public import Finish.Opening

/-! Pin the two executions to the very same obligation that
supplies the lower and upper clock arguments, adding ordinary
completed work periods to the requests. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
noncomputable section

/- CLAUDE_1, 22 December 2026. The relight proof never uses which window was
requested, so the condition is dropped. `actual` now covers every window. -/
def need {D : Design} {δ : ℝ} {j : Stage D δ} (_ : j.RecoveryWindow) : Prop := True

/-- Existing census plus ordinary pairs. This strengthens the
consumer scope of relight. No new service claim is taken as proved. -/
def actualOn (z : Gacs.Paper.Frontier.Shift) : Prop :=
  letI := z
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e →
      ∀ {i v a b r}, e.Remaining i v a b r → e.PendingService v a b →
        e.disrupted v a b → (e.nearEdge ∨ e.chargedLosses v a) →
        Stage.RecoveryWindow.Spread.exposure e v a →
        (e.Marginal v ∨ Stage.RecoveryWindow.Spread.twice e v a ∨
          Stage.RecoveryWindow.Spread.late e v) → e.lit v

/-- The same with the stored clock. -/
def actual : Prop := actualOn Gacs.Paper.Frontier.Shift.stored

end
end Gacs.Paper.Frontier.GTargets

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
variable {D : Design} {δ : ℝ} {j : Stage D δ} (e : j.Task)
    {r k : Fin 3} {i : ℕ} {t v a b : Time}


structure Choice where
  other : Bool
  notice : Bool → ℕ → Time
  tag : Bool → ℕ → Time

/-- A date selector certified on the physical task. The only
free choices are which of the two actual intact passes to read
and the observation date of each input register. -/
def SelectionGoal : Prop :=
  ∀ g {j : Stage (Assembly.receiver.design g) g.val} (e : j.Task),
    GTargets.actual → j.startBirth →
    ∃ select : Choice → Slice, ∀ q,
      localCalls g e (select q) ∧ paid g e (select q) ∧
      (select q).notice = q.notice ∧ (select q).tag = q.tag

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
