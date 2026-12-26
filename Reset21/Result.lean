module

public import Barrier21.Result
public import Reset21.Blank
public import Reset21.Source

/-! An actual last stamp with a first gap, even when the stamp was vacant. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Nineteen Twenty Gap15 Seventeen
open Stage WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {c r : Time} {e : j.New}

theorem LastStamp.reset (init : j.startBirth) (spent : SpentAfter j e.x e.v)
    (last : LastStamp j e.x c e.v) (gap : FirstGap j e.x c r e.v) :
    EarlyStrike j e.x c r ∨ (DistantStrike j e.x r e.v ∧ ResetBlank j e.x r ∧
      ∃ x z, blankEnd j.s r < z ∧ LastOwner (g:=g) j e.x x z e.v) := by
  by_cases early : EarlyStrike j e.x c r
  · exact .inl early
  have distant := (LastStamp.first_barrier init spent last gap).resolve_left early
  obtain ⟨l,b,down⟩ := Reset.wide init last gap early distant
  have now := e.cap.1.2.2
  exact .inr ⟨distant,down.blank last,down.returned last now⟩

theorem reset_origin : ResetGoal := by
  intro g j init _ e _ _ _ _ spent _ _ _ _ _ _
  exact ⟨Reset.source j e.x,fun _ _ last gap => LastStamp.reset init spent last gap⟩

theorem restore_reset : ResetRest → BarrierRest := by
  intro rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits barrier
  exact rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits barrier
    (reset_origin g j init seen e ord old renewed fresh spent noEarly dry window fork exits barrier)

theorem reset_result : ResetCheck := ⟨reset_origin,restore_reset⟩

end
end Gacs.Paper.Frontier.Cradle.Glass
