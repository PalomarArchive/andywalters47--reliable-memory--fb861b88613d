module

public import Twin22.Protection

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open Nineteen Stage WorkBand.Cycle WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 6000

theorem twin_print : TwinPrint := by
  intro g j init _ e _ _ _ _ _ _ _ _ _ _ _ _ _ recent _ blank native _ _ case₀
  exact Twin.impression init recent blank native case₀

theorem restore_twin : TwinRest → PhaseRest := by
  intro rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits barrier reset
    post recent cone blank native shoulder phase
  by_cases yes : Twin j e
  · exact twin_print g j init seen e ord old renewed fresh spent noEarly dry window fork exits
      barrier reset post recent cone blank native shoulder phase yes
  exact rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits
    barrier reset post recent cone blank native shoulder phase yes

theorem twin_result : TwinCheck := ⟨twin_print,restore_twin⟩

end
end Gacs.Paper.Frontier.Cradle.Glass
