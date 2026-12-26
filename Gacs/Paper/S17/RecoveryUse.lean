module

public import Gacs.Paper.S17.RecoveryLong
public import Gacs.Paper.S17.ReserveIncident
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

/-! §17.2 → §20.2. The service premise is invoked only on two real clock histories, a genuinely short completed pair and a disputed ongoing wait with a paid early accepted capture. No invented window is eligible. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Gap15
variable {p : Design} {δ : ℝ} {j : Stage p δ} {x : ℤ} {i m k : ℕ} {a b t v u w : Time}

/-- The two sources of recovery calls on a physical stage. -/
inductive Requested : j.RecoveryWindow → Prop
  | pair (p : j.Closed) (short : p.v < p.u+j.s.next.low) : Requested p.window
  | ongoing {w v : Time} (p : j.Pending) (d : p.Record p.v w v)
      (room : Lift21.wideEnough ≤ j.s.plan.R) (left : p.remaining)
      (start : 3*j.s.high ≤ w) (early : p.roomAt w) :
      Requested (d.window room left.1 start)

def restoredOnDemand (j : Stage p δ) :=
  ∀ q : j.RecoveryWindow, Requested q → q.recovery

theorem Closed.from_service (q : j.Closed) (room : 400000000 ≤ j.s.plan.R)
    (safe : handover j.r j.h) (service : j.restoredOnDemand) :
    q.u+j.s.next.low ≤ q.v := by
  by_cases short : q.v < q.u+j.s.next.low
  · exact q.paid_duration room safe (service _ (.pair q short))
  exact le_of_not_gt short

end Stage

end
end Gacs.Paper.Frontier
