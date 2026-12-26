module

public import Mass22.Family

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

theorem mass_at (init : j.startBirth) (spent : SpentAfter j e.x e.v) : Mass j e := by
  intro c r last gap
  have hinge := Hinge.hinge last gap
  refine ⟨hinge,?_⟩
  intro X z hit
  rcases le_or_gt (16*r) (16*z+halfRead j.s) with near|old
  · exact .inl ⟨near,Dawn.retirement init spent last hit gap.after gap.toGapDates near⟩
  have now := e.cap.1.2.2
  have late : Mass.Late j e.x c r e.v X z :=
    ⟨init,spent,gap,Damage.cluster_of last hit,old,hinge.2.2,now⟩
  exact .inr ⟨old,late.family⟩

theorem mass_goal : MassGoal := by
  intro g j init seen e ord old renewed fresh spent
    noEarly dry window fork exits barrier reset
    post recent cone blank native shoulder phase twin wake pace retire spring debit recall₀ dawn span onset delay reach cross no prior source
  exact mass_at init spent

theorem restore_mass : MassRest → ProvenanceRest := by
  intro rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits barrier reset
    post recent cone blank native shoulder phase twin wake pace retire spring debit recall₀ dawn span onset delay reach cross no prior source
  exact rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits
    barrier reset post recent cone blank native shoulder phase twin wake pace retire spring debit recall₀ dawn span onset delay reach cross no prior source
    (mass_at init spent)

theorem mass_result : MassCheck := ⟨mass_goal,restore_mass⟩

end
end Gacs.Paper.Frontier.Cradle.Glass
