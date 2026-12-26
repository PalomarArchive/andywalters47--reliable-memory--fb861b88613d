module

public import Finish.MendLate
public import Finish.Leave

/-! CLAUDE_1, 23 December 2026. §§19.12, 20.2. The end of a period struck by one island carries the selected output. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
set_option linter.concreteInstances false
open MeasureTheory Eleven Twelve Thirteen Fifteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 4000000

/-- **The former field `finishIsland`.** -/
theorem finish_island (g : Goal) (j : Stage (Assembly.receiver.design g) g.val) (e : j.Task) (wet : e.Struck)
    (init : j.startBirth) :
    let w := Shelter.select e GTargets.relight_bound init (Shelter.canonical e GTargets.relight_bound init)
    Twenty.finish j.r j.h e.x e.a e.v (Shelter.projected g e w) :=
  finish_of_candidate init e wet.hit GTargets.relight_bound _
    (stands init wet.hit GTargets.relight_bound _)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.finish_island
