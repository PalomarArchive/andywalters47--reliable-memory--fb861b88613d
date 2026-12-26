module

public import Gacs.Paper.S17.ApertureRoute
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

/-! G · §17.2 → §20.2. The clock bounds need recovery only if the member tests have a real scar. Physical service on the late interior and direct placement elsewhere suffice, without requiring these specific strategies of other proofs. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} {j : Stage p e}


namespace RecoveryWindow
variable (q : j.RecoveryWindow)

/-- Two warm dwells on an actual scar, requiring the six-width reserve. -/
def scarResponse :=
  ∀ {i v a b}, q.Urgent i v a b → (∃ k < j.s.Q, q.scar k) → q.lit v

theorem of_service (f : Gap15.funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (jobs : q.serviceCases) : q.scarResponse :=
  fun {_ _ _ _} d _ => recover f init big jobs d

theorem recover_scar (f : Gap15.funded j.s) (run : q.scarResponse) : q.recovery := by
  intro i v a b duty
  by_cases hit : ∃ k < j.s.Q, q.scar k
  · exact run duty hit
  push Not at hit
  exact duty.no_scar f hit

end RecoveryWindow


end Stage

end
end Gacs.Paper.Frontier
