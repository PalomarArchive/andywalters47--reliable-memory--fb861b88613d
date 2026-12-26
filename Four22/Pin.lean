module

public import Mine.Four
public import Mine.FreshSeam
public import Mine.BayAge
public import Mine.DepthTip
public import Zero22.Result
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

/-! A sufficient route to the existing relight projection. The ledger
continues to charge TipOrLate at Frontier. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical
noncomputable section

/-- On a dark planted inlet ask for SnapFacts only in the presence of
a later addressed loss, without localizing that loss to the inlet. -/
def LateSnap : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r →
      offEnds e → ¬e.lit v → ∀ r', Inlet e r' → e.planted r' a (lastDate j v) →
        Spread.late e v → ∃ T : Finset Time, T.card ≤ 2 ∧ e.SnapFacts r' v T

/-- All four inputs remain explicit and are sufficient on this machine. -/
def FourInputs : Prop :=
  LateSnap → NearBrinkOnce → NearReachWorn → FreshEnds → TipOrLate

end
end Gacs.Paper.Frontier.GTargets
