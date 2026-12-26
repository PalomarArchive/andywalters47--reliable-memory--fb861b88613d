module

public import Bind22.EndBinds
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

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Gap15
open Stage Stage.RecoveryWindow Stage.RecoveryWindow.Spread Stage.Chain
open scoped Classical ENNReal
set_option autoImplicit false

def WideRead : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r → ∀ r' : Rims j.s, e.WideEnd r' →
      e.heldFlanks r' a (dusk55 j v) → j.Swept e.y r' (eve_w j v) (dusk55 j v) →
      ∀ m, 1 ≤ m → m ≤ 990 → e.quietAt r' v ∅ m → slot j v (m+4)+3700*j.s.high ≤ dusk55 j v → e.lit v
end Gacs.Paper.Frontier.GTargets
