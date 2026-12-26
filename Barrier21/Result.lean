module

public import Exit21.Result
public import Barrier21.Fee

/-! At the actual first loss, either the cluster was early or a
distant flank witnesses old stock and a very late strike. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Nineteen Twenty Gap15 Seventeen
open Stage WorkBand WorkBand.Cycle Damage Barrier
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {c r : Time} {e : j.New}

theorem LastStamp.first_barrier (init : j.startBirth) (spent : SpentAfter j e.x e.v)
    (last : LastStamp j e.x c e.v) (gap : FirstGap j e.x c r e.v) :
    EarlyStrike j e.x c r ∨ DistantStrike j e.x r e.v := by
  by_cases hit : EarlyStrike j e.x c r
  · exact .inl hit
  obtain ⟨X,h,cluster⟩ := cluster_exists last
  obtain ⟨l,b,down⟩ := collapse last gap (cluster.old_enough init last) hit
  obtain ⟨D,side⟩ := corridor_far j e.x X
  have now := e.cap.1.2.2
  exact .inr (distant last down cluster side now spent)

theorem LastStamp.barrier (init : j.startBirth) (spent : SpentAfter j e.x e.v)
    (last : LastStamp j e.x c e.v) (cr : c ≤ r) (gap : GapDates j e.x r e.v) :
    ∃ u, FirstGap j e.x c u e.v ∧ (EarlyStrike j e.x c u ∨ DistantStrike j e.x u e.v) := by
  obtain ⟨u,first⟩ := first_gap last cr gap
  exact ⟨u,first,LastStamp.first_barrier init spent last first⟩

theorem return_barrier : BarrierGoal := by
  intro g j init _ e _ _ _ _ spent _ _ window _ _ c last occupied
  obtain ⟨r,cr,gap⟩ := LastStamp.occupied_loss last window occupied
  exact LastStamp.barrier init spent last cr gap.toGapDates

theorem restore_barrier : BarrierRest → ExitRest := by
  intro rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits
  exact rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits
    (return_barrier g j init seen e ord old renewed fresh spent noEarly dry window fork exits)

theorem barrier_result : BarrierCheck := ⟨return_barrier,restore_barrier⟩

end
end Gacs.Paper.Frontier.Cradle.Glass
