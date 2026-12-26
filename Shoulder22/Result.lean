module

public import Shoulder22.Capture

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open Nineteen Stage WorkBand.Cycle WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 6000

theorem Shoulder.impression {g : Goal} {j : MachineStage g} {e : j.New}
    (init : j.startBirth) (case₀ : Shoulder j e) : sealedRead (g:=g) j e := by
  obtain ⟨c,X,z,x,b,last,cluster,owner,late,near,regime⟩ := case₀
  have route : Shoulder.Route j e c X z x b := ⟨init,.inl last.toRecentStamp,cluster,owner,late⟩
  rcases regime with ⟨short,safe⟩|⟨long,close,no⟩
  · exact route.short near short safe
  exact route.long last near close long no

theorem shoulder_print : ShoulderPrint := by
  intro g j init _ e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ case₀
  exact Shoulder.impression init case₀

theorem restore_shoulder : ShoulderRest → NativeRest := by
  intro rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits barrier reset
    post recent cone blank native
  by_cases near : Shoulder j e
  · exact shoulder_print g j init seen e ord old renewed fresh spent noEarly dry window fork exits
      barrier reset post recent cone blank native near
  exact rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits
    barrier reset post recent cone blank native near

theorem shoulder_result : ShoulderCheck := ⟨shoulder_print,restore_shoulder⟩

end
end Gacs.Paper.Frontier.Cradle.Glass
