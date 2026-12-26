module

public import Gacs.Paper.Frontier.CurtainPriorStand

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Curtain
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Parity Live.Parity.Height
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
variable {D : Design} {δ : ℝ} {j : Stage D δ} {e : j.RecoveryWindow}
    {k i l r : ℕ} {s : Level} {t v a b u w : Time}


/-- One symbol mask covers the entire interval from capture,
including damage before any protected Compute pass. -/
theorem prior : PriorGoal := by
  intro D δ j e i t r scale room h z cap
  obtain ⟨scar,edge,covers⟩ := spaceWithEdge e scale room h z.core.size
  refine ⟨scar,edge,?_⟩
  intro p away within bit fit
  obtain ⟨mid,safe⟩ := covers p away within bit fit
  have band := fun v d => priorStand z (Stage.Pending.room_of_width j.s room) mid safe cap
    (v:=v) d
  obtain ⟨life,free⟩ := Stage.patch_ready (mid.smaller (by decide))
    (safe.sub (by decide) le_rfl z.date.2) z.date.1 (fun v d => (band v d).1)
  exact ⟨life,fun v d => (band v ⟨d.1,d.2.le⟩).2 d.2,free⟩

#print axioms prior
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Curtain

