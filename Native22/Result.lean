module

public import Blank22.Result
public import Native22.Semantics
public import Native22.Scrub

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open Nineteen Stage WorkBand.Cycle WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 6000

theorem DryVacant.impression {g : Goal} {j : MachineStage g} {e : j.New}
    (init : j.startBirth) (spent : SpentAfter j e.x e.v)
    (case₀ : DryVacant j e) : sealedRead (g:=g) j e := by
  obtain ⟨c,last,safe⟩ := case₀
  have current := e.cap
  obtain ⟨link,vacant⟩ := last.dry_link init spent safe current
  obtain ⟨a,date,clear⟩ := last.dry_start init safe
  exact (last.no_scrub current link vacant clear date.le).elim

theorem native_print : NativePrint := by
  intro g j init _ e _ _ _ _ spent _ _ _ _ _ _ _ _ _ _ _ case₀
  exact DryVacant.impression init spent case₀

theorem restore_native : NativeRest → BlankRest := by
  intro rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits barrier reset post recent cone blank
  by_cases native : DryVacant j e
  · exact native_print g j init seen e ord old renewed fresh spent noEarly dry window fork exits
      barrier reset post recent cone blank native
  exact rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits
    barrier reset post recent cone blank native

theorem native_result : NativeCheck := ⟨native_print,restore_native⟩

end
end Gacs.Paper.Frontier.Cradle.Glass
