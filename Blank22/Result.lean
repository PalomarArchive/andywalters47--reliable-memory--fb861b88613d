module

public import Blank22.Before
public import Blank22.Keep

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open Nineteen Stage WorkBand.Cycle WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 6000

theorem BlankBook.impression {g : Goal} {j : MachineStage g} {e : j.New}
    (init : j.startBirth) (dry : DrySpent j e.x e.v) (reset : ResetOrigin j e)
    (book : BlankBook j e) : sealedRead (g:=g) j e := by
  obtain ⟨missing,x,b,X,z,owner,cluster,regime⟩ := book
  have route : Blank.Route j e (bookStart j e.v) X z x b :=
    ⟨init,missing,rfl,cluster,owner⟩
  rcases regime with far|⟨horizon,clock⟩
  · exact Blank.Early.impression ⟨route,far⟩ reset dry
  exact Blank.Later.keep ⟨route,horizon,clock⟩

theorem blank_print : BlankPrint := by
  intro g j init _ e _ _ _ _ _ _ dry _ _ _ _ reset _ _ _ book
  exact BlankBook.impression init dry reset book

theorem restore_blank : BlankRest → ConeRest := by
  intro rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits barrier reset post recent cone
  by_cases book : BlankBook j e
  · exact blank_print g j init seen e ord old renewed fresh spent noEarly dry window fork exits
      barrier reset post recent cone book
  exact rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits
    barrier reset post recent cone book

theorem blank_result : BlankCheck := ⟨blank_print,restore_blank⟩

end
end Gacs.Paper.Frontier.Cradle.Glass
