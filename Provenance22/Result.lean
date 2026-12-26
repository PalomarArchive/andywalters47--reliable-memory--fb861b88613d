module

public import Provenance22.Classify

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

theorem provenance_goal : ProvenanceGoal := by
  intro g j init seen e ord old renewed fresh spent noEarly dry window fork exits barrier reset
    post recent cone blank native shoulder phase twin wake pace retire spring debit recall₀ dawn span onset delay reach cross no prior
  exact Provenance.classified init window reset native no prior

theorem restore_provenance : ProvenanceRest → BlackoutRest := by
  intro rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits barrier reset
    post recent cone blank native shoulder phase twin wake pace retire spring debit recall₀ dawn span onset delay reach cross no prior
  exact rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits
    barrier reset post recent cone blank native shoulder phase twin wake pace retire spring debit recall₀ dawn span onset delay reach cross no prior
    (Provenance.classified init window reset native no prior)

theorem provenance_result : ProvenanceCheck := ⟨provenance_goal,restore_provenance⟩

end
end Gacs.Paper.Frontier.Cradle.Glass
