module

public import Recent22.Before
public import Recent22.After

/-! A single clock based on the absence of home members protects both
writer dates. Only the utility letters of the actual reading are consumed. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open Nineteen Stage WorkBand.Cycle WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 6000

theorem RecentStrike.impression {g : Goal} {j : MachineStage g} {e : j.New}
    (init : j.startBirth) (restart : ResetOrigin j e) (recent : RecentStrike j e) :
    sealedRead (g:=g) j e := by
  intro scar fits
  obtain ⟨c,X,z,x,b,last,cluster,owner,far⟩ := recent
  have route : Recent.Route j e c X z x b := ⟨init,last,cluster,owner,far⟩
  obtain ⟨r,rb,soon,read⟩ := route.read restart
  have shield := route.collar fits
  rcases le_total (z+540*halfRead j.s) b with late|early
  · obtain ⟨a,w,dye,vote⟩ := route.afterVote shield late read rb soon
    exact route.keep shield vote
  obtain ⟨a,w,dye,vote⟩ := route.beforeVote scar early read rb soon
  exact route.keep shield vote

theorem recent_print : RecentPrint := by
  intro g j init _ e _ _ _ _ _ _ _ _ _ _ _ restart _ recent
  exact RecentStrike.impression init restart recent

theorem restore_recent : RecentRest → PostRest := by
  intro rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits barrier reset post
  by_cases recent : RecentStrike j e
  · exact recent_print g j init seen e ord old renewed fresh spent noEarly dry window fork exits
      barrier reset post recent
  exact rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits barrier reset post recent

theorem recent_result : RecentCheck := ⟨recent_print,restore_recent⟩

end
end Gacs.Paper.Frontier.Cradle.Glass
