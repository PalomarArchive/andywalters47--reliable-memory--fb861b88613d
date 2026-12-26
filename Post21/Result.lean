module

public import Post21.Write

/-! Restore the original impression at a real later reading. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open WorkBand.Cycle WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 6000

theorem PostStrike.impression {g : Goal} {j : MachineStage g} {e : j.New}
    (init : j.startBirth) (restart : ResetOrigin j e) (post : PostStrike j e) :
    sealedRead (g:=g) j e := by
  intro scar fits
  obtain ⟨c,X,z,x,b,last,cluster,owner,far⟩ := post
  have route : Post.Route j e c X z x b := ⟨init,last,cluster,owner,far⟩
  obtain ⟨a,w,dye,quote,date,voted⟩ := route.vote restart
  have shield := route.collar fits
  have ink := route.write shield quote date voted
  exact route.keep quote date voted (fun f away k => (shield.2 f away k).1) ink

theorem post_print : PostPrint := by
  intro g j init _ e _ _ _ _ _ _ _ _ _ _ _ restart post
  exact PostStrike.impression init restart post

theorem restore_post : PostRest → ResetRest := by
  intro rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits barrier reset
  by_cases post : PostStrike j e
  · exact post_print g j init seen e ord old renewed fresh spent noEarly dry window fork exits
      barrier reset post
  exact rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits barrier reset post

theorem post_result : PostCheck := ⟨post_print,restore_post⟩

end
end Gacs.Paper.Frontier.Cradle.Glass
