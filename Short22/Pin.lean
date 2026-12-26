module

public import Middle22.Result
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

/-! R152 at EndLate. Exclude brink only after proving its full case
on this same window, including overlap with a clipped tip. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open Stage Stage.RecoveryWindow Stage.RecoveryWindow.Spread
noncomputable section
set_option autoImplicit false

def WideLate : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e →
      ∀ {i v a b r}, e.Remaining i v a b r → e.PendingService v a b →
        e.disrupted v a b → (e.nearEdge ∨ e.chargedLosses v a) →
        late e v → nearEnds e → ¬brink e → e.lit v

def ShortLate : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e →
      ∀ {i v a b r}, e.Remaining i v a b r → e.PendingService v a b →
        e.disrupted v a b → (e.nearEdge ∨ e.chargedLosses v a) →
        late e v → nearEnds e → brink e → e.lit v

theorem split_end_late (rest : WideLate) (edge : ShortLate) : EndLate := by
  intro g j init e req i v a b r rem pending halt toll after near
  by_cases short : brink e
  · exact edge g j init e req rem pending halt toll after near short
  exact rest g j init e req rem pending halt toll after near short

end
end Gacs.Paper.Frontier.GTargets
