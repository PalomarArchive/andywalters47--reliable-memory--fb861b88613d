module

public import Cone22.Keep

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open Nineteen Stage WorkBand.Cycle WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 6000

theorem ConeRead.impression {g : Goal} {j : MachineStage g} {e : j.New}
    (init : j.startBirth) (read : ConeRead j e) : sealedRead (g:=g) j e := by
  obtain ⟨c,X,z,x,b,last,cluster,owner,late,horizon,clock⟩ := read
  have route : Cone.Route j e c X z x b := ⟨init,last,cluster,owner,late,horizon,clock⟩
  exact route.keep

theorem cone_print : ConePrint := by
  intro g j init _ e _ _ _ _ _ _ _ _ _ _ _ _ _ _ read
  exact ConeRead.impression init read

theorem restore_cone : ConeRest → RecentRest := by
  intro rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits barrier reset post recent
  by_cases read : ConeRead j e
  · exact cone_print g j init seen e ord old renewed fresh spent noEarly dry window fork exits
      barrier reset post recent read
  exact rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits
    barrier reset post recent read

theorem cone_result : ConeCheck := ⟨cone_print,restore_cone⟩

end
end Gacs.Paper.Frontier.Cradle.Glass
