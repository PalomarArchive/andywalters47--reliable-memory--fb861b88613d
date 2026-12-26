module

public import Break22.Window

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open Nineteen Stage WorkBand.Cycle WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 6000

theorem break_goal : BreakGoal := by
  intro g j init _ e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ native _ _ _ _ _
  exact Break.necessary init native

theorem restore_break : BreakRest → PaceRest := by
  intro rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits barrier reset
    post recent cone blank native shoulder phase twin wake pace
  exact rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits
    barrier reset post recent cone blank native shoulder phase twin wake pace
    (break_goal g j init seen e ord old renewed fresh spent noEarly dry window fork exits
      barrier reset post recent cone blank native shoulder phase twin wake pace)

theorem break_result : BreakCheck := ⟨break_goal,restore_break⟩

end
end Gacs.Paper.Frontier.Cradle.Glass
