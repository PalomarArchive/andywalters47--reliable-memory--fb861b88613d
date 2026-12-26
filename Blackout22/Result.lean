module

public import Blackout22.Book

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Ridge Ridge.Barrier Damage
open Stage.Doom
open Spine Spine.Passage.Chain
variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {a b t v u w h r p q z c l d s E : Time}
    {i k n m : ℕ} {e : j.New}

theorem blackout_goal : BlackoutGoal := by
  intro g j init seen e ord old renewed fresh spent noEarly dry window fork exits barrier reset
    post recent cone blank native shoulder phase twin wake pace retire spring debit recall₀ dawn span onset delay reach cross no
  obtain ⟨d,prev⟩ := Blackout.recent init blank onset reach cross no
  obtain ⟨u,du,uv,past,last⟩ := j.latest_before prev.stamp prev.strict
  have final : LastStamp j e.x u e.v :=
    ⟨⟨past,uv,prev.recent.trans (add_le_add_left du _)⟩,last⟩
  exact ⟨u,final,fun _ _ owner => Cross.ownerBefore init native delay reach cross final owner⟩

theorem restore_blackout : BlackoutRest → PassageRest := by
  intro rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits barrier reset
    post recent cone blank native shoulder phase twin wake pace retire spring debit recall₀ dawn span onset delay reach cross no
  exact rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits
    barrier reset post recent cone blank native shoulder phase twin wake pace retire spring debit recall₀ dawn span onset delay reach cross no
    (blackout_goal g j init seen e ord old renewed fresh spent noEarly dry window fork exits
      barrier reset post recent cone blank native shoulder phase twin wake pace retire spring debit recall₀ dawn span onset delay reach cross no)

theorem blackout_result : BlackoutCheck := ⟨blackout_goal,restore_blackout⟩

end
end Gacs.Paper.Frontier.Cradle.Glass
