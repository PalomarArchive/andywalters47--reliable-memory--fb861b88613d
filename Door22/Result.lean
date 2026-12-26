module

public import Door22.Select
public import Door22.Wall
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! R144 on the guarded assembly. The same chosen opening supplies the
pulse, the endpoint equality and the slot at the Direct18 caller. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gap15
open Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val}
  {e : j.RecoveryWindow} {i : ℕ} {v a b : Time} {r : Rims j.s}

theorem opening_pulse : OpeningPulse := by
  intro g j init e i v a b q r s T chosen first last seen
  have f := Stage.paid (Assembly.receiver.room g) j
  have big := le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
  exact q.pulse_at_end f init big chosen first last seen

/-- Cover the entire early run without assuming Still, including the
3700-dwell tail of slot five. Keep the same physical endpoint. -/
theorem early_end_pulse (init : j.startBirth) (q : e.Urgent i v a b) (ch : ChosenEnd e r) :
    e.EndPulse r (slot j v 1) (slot j v 5+3700*j.s.high) := by
  have f := Stage.paid (Assembly.receiver.room g) j
  have big := le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
  have border : (r.L = 0 ∧ r.R ≤ 21) ∨ (r.R = j.s.Q ∧ j.s.Q ≤ r.L+21) := by
    have len := ch.shape.short
    have end₀ := ch.endAt
    unfold Rims.length at len
    omega
  have protectedAt := brink_planted q f init big ch.shape.clear border
  refine opening_pulse g j init e q ch ?_ ?_ (still_outside protectedAt (n:=4) (by decide))
  · unfold Stage.RecoveryWindow.slot
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans le_self_add
  unfold Stage.RecoveryWindow.slot
  rw [show v+45490*j.s.high+((5:ℕ):Time)*(54475*j.s.high)+3700*j.s.high = v+321565*j.s.high by push_cast; ring]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

theorem brink_five (init : j.startBirth) (q : e.Urgent i v a b) (tip : nearTipL e)
    (edge : brink e) : ∃ r : Rims j.s, ChosenEnd e r ∧
      (r.L = 0 ∨ r.R = j.s.Q) ∧ e.EndPulse r (slot j v 1) (slot j v 5+3700*j.s.high) := by
  obtain ⟨r,h⟩ := choose_end init q tip edge
  exact ⟨r,h,h.endAt,early_end_pulse init q h⟩

theorem door_to_tip :
    LateSnap18 → EndSlot → ReachWithoutCore → FreshEnds → TipOrLate :=
  pulse_to_tip opening_pulse

end
end Gacs.Paper.Frontier.GTargets
