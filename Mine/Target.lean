module

public import Mine.FewHits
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

/-! relight's exact statement from machine facts. This file only joins the counting to the reduction. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Stage Stage.RecoveryWindow
noncomputable section

/-- Input 1 after counting. For a strike of at most 19 pitches, some opening of at most 21 holds
every loss, its exterior survives, each loss is near a first loss, and no bid fails. -/
def TracedLosses : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r →
      ¬e.nearEdge → ¬wide e → ¬e.lit v → ∃ r', e.Lane r' ∧ e.Traced r' v ∧
        (∀ n < 1100, e.planted r' a (j.warmEnd (slot j v n) r')) ∧
        ∀ n < 1100, ¬Chain.LostBid j e.y r' (purged j.A (slot j v n)) (j.warmEnd (slot j v n) r')

theorem calm_of_traced (work : TracedLosses) : CalmSlot := by
  intro g j init e req i v a b r rem far thin dark
  obtain ⟨r',shape,tr,out,bids⟩ := work g j init e req rem far thin dark
  exact ⟨r',shape,RecoveryWindow.calm_of_traced (lt_of_lt_of_le (by decide) shape.l)
    (by have := shape.h;omega) tr out bids⟩

theorem actual_of_facts (one : TracedLosses) (two : CalmMeets) (three : NearEnd)
    (four : WideStrike) : actualOn ‹_› := actual_of_four (calm_of_traced one) two three four
end
end Gacs.Paper.Frontier.GTargets
#print axioms Gacs.Paper.Frontier.GTargets.actual_of_facts
