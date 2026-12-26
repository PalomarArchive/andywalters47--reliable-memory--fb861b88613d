module

public import Anchor22.Result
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

/-! R146 at LateOnly. All later losses remain in scope at a true end,
including exact overlap with the brink. The central case closes first. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open Stage Stage.RecoveryWindow Stage.RecoveryWindow.Spread
noncomputable section
set_option autoImplicit false

/-- The strikes left to an opening that reaches an end: a struck pitch has fewer than 22 others on one side, or it has
exactly 22 there and the strike is at most 19 pitches long. -/
def nearEnds {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} (e : j.RecoveryWindow) : Prop :=
  ¬offEnds e ∨ (¬wide e ∧ ∃ k < j.s.Q, e.scar k ∧ (k < 23 ∨ j.s.Q ≤ k+23))

def EndLate : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e →
      ∀ {i v a b r}, e.Remaining i v a b r → e.PendingService v a b →
        e.disrupted v a b → (e.nearEdge ∨ e.chargedLosses v a) →
        late e v → nearEnds e → e.lit v

def InteriorLate : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e →
      ∀ {i v a b r}, e.Remaining i v a b r → e.PendingService v a b →
        e.disrupted v a b → (e.nearEdge ∨ e.chargedLosses v a) →
        late e v → ¬nearEnds e → e.lit v

theorem split_late (rest : EndLate) (inside : InteriorLate) : LateOnly := by
  intro g j init e req i v a b r rem pending halt toll after
  by_cases near : nearEnds e
  · exact rest g j init e req rem pending halt toll after near
  exact inside g j init e req rem pending halt toll after near

end
end Gacs.Paper.Frontier.GTargets
