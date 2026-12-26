module

public import Phase22.Paid

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open Nineteen Stage WorkBand.Cycle WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 6000

theorem Phase.impression {g : Goal} {j : MachineStage g} {e : j.New}
    (init : j.startBirth) (case₀ : Phase j e) : sealedRead (g:=g) j e := by
  obtain ⟨c,X,z,x,b,last,cluster,owner,late,near,short,safe⟩ := case₀
  have route : Shoulder.Route j e c X z x b := ⟨init,.inl last.toRecentStamp,cluster,owner,late⟩
  exact route.short near short (fun writer => safe (Phase.transfer route near short writer))

theorem phase_print : PhasePrint := by
  intro g j init _ e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ case₀
  exact Phase.impression init case₀

theorem restore_phase : PhaseRest → ShoulderRest := by
  intro rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits barrier reset
    post recent cone blank native shoulder
  by_cases yes : Phase j e
  · exact phase_print g j init seen e ord old renewed fresh spent noEarly dry window fork exits
      barrier reset post recent cone blank native shoulder yes
  exact rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits
    barrier reset post recent cone blank native shoulder yes

theorem phase_result : PhaseCheck := ⟨phase_print,restore_phase⟩

end
end Gacs.Paper.Frontier.Cradle.Glass
