module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.ShelterSlice
public import Gacs.Paper.Frontier.SoonPass
public import Gacs.Paper.Frontier.WorkBandExecution
public import Gacs.Paper.Frontier.WorkRecovery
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

/-! §§8, 19.4–12 and 20. One actual Eval interval inside a struck
work period. Control outside this interval need not satisfy Stretch.
The end result is a full work and the same early observation for
atomicity and the induction to the next level. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access
open Stage Stage.Ballot Stage.Pending Loading Loading.Post
set_option maxRecDepth 4100
set_option maxHeartbeats 2400000
variable (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} (e : j.Task)

def door (w : Slice) :=
  ∃ t, MailTime.soon g j e t ∧ j.sees (arg g e w) =
    j.sees (MailTime.momentInput g j e t)

def Works (w : Slice) :=
  let z := watch Assembly.receiver g e (report g e w)
  (arg g e w).center = fromRow j.r j.h e.x e.u ∧ j.proper (arg g e w) ∧
    z.heard ∧ z.ticks ∧ z.service ∧ z.action

/-- The 8.11 machine law and the 9.3 program pay for the
work from an observed reset and physical calls in just this interval. -/
def LocalGoal : Prop :=
  ∀ g {j : Stage (Assembly.receiver.design g) g.val} (e : j.Task) (w : Slice), j.startBirth →
  (watch Assembly.receiver g e (report g e w)).starts →
  localCalls g e w → paid g e w → Works g e w

/-- Verify the old cycle consumer and its fast tap under one
early date for the two physically frozen ports. -/
def Target : Prop :=
  ∀ g {j : Stage (Assembly.receiver.design g) g.val} (e : j.Task) (w : Slice),
    j.startBirth → Twenty.Clock j.r j.h j.c j.M →
    (watch Assembly.receiver g e (report g e w)).starts →
    localCalls g e w → paid g e w →
    Twenty.finish j.r j.h e.x e.a e.v (projected g e w) →
    (Twenty.guarded j.r j.h e.x e.a true → door g e w) →
    (∃ out, Run Assembly.receiver g e out) ∧
    (Twenty.guarded j.r j.h e.x e.a true → MailTime.fast g j e)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
