module

public import Mine.SeamRow

/-! The inputs of relight's exact statement other than the seam clocks. Strikes within 48 pitches of an end
go to the end case, and the opening keeps 46 pitches on each side. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section

/-- A struck pitch lies within 48 of an end. -/
def nearTip {D : Design} {δ : ℝ} {j : Stage D δ} (e : j.RecoveryWindow) : Prop :=
  ∃ k < j.s.Q, e.scar k ∧ (k < 48 ∨ j.s.Q ≤ k+48)

/-- Input 1. -/
def Traces : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r →
      ¬nearTip e → ¬wide e → ¬e.lit v → ∃ r', e.Lane r' ∧ 46 ≤ r'.L ∧ r'.R+46 ≤ j.s.Q ∧
        e.Traced r' v ∧ (∀ n < 1100, e.planted r' a (j.warmEnd (slot j v n) r')) ∧
        ∀ n < 1100, ¬Chain.LostBid j e.y r' (purged j.A (slot j v n)) (j.warmEnd (slot j v n) r')

/-- Input 3. -/
def NearTip : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r → nearTip e → e.lit v

end
end Gacs.Paper.Frontier.GTargets
