module

public import Aperture22.Result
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

/-! R144. Fix the true endpoint and the opening before selecting the slot.
The final implication will supply the pulse for this very opening. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15 Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false

def TightEnd {p : Design} {d : ℝ} {j : Stage p d} (e : j.RecoveryWindow) (r : Rims j.s) : Prop :=
  r.length ≤ 18 ∧ ((r.L = 0 ∧ e.scar (r.R-1)) ∨ (r.R = j.s.Q ∧ e.scar r.L))

structure ChosenEnd {p : Design} {d : ℝ} {j : Stage p d} (e : j.RecoveryWindow) (r : Rims j.s) : Prop where
  shape : e.Verge r
  endAt : r.L = 0 ∨ r.R = j.s.Q
  separate : e.Apart true ∧ e.Apart false → r.length = 21
  tight : ¬(e.Apart true ∧ e.Apart false) → TightEnd e r

def EndSlot : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r → nearTipL e → ¬e.lit v →
      brink e → ∃ r' : Rims j.s, ChosenEnd e r' ∧ ∃ n < 1000, e.Still r' a v n ∧
        ¬j.RimLate e.y (slot j v n+3700*j.s.high) (slot j v (n+1)+3700*j.s.high)

def OpeningPulse : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow) {i v a b}, e.Urgent i v a b →
      ∀ {r s T}, ChosenEnd e r → v+35632*j.s.high ≤ s → T ≤ v+60000000*j.s.high →
        e.planted r a T → e.EndPulse r s T

theorem opening_to_direct (pay : OpeningPulse) (hold : EndSlot) : Direct18 := by
  intro g j init e req i v a b r rem side dark near
  obtain ⟨rim,ch,n,ok,still,late⟩ := hold g j init e req rem side dark near
  refine ⟨rim,ch.shape,n,ok,still,fun _ _ => pay g j init e rem.toUrgent ch ?_ ?_ still.outside,late⟩
  · unfold Stage.RecoveryWindow.slot
    exact ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans le_self_add).trans le_self_add
  refine (add_le_add_left (slot_mono j v (show n+1 ≤ 1000 by omega)) _).trans ?_
  unfold Stage.RecoveryWindow.slot
  rw [show v+45490*j.s.high+((1000:ℕ):Time)*(54475*j.s.high)+3700*j.s.high = v+54524190*j.s.high by push_cast; ring]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

theorem pulse_to_tip (pay : OpeningPulse) (late : LateSnap18) (hold : EndSlot) :
    ReachWithoutCore → FreshEnds → TipOrLate :=
  aperture_to_tip late (opening_to_direct pay hold)

end
end Gacs.Paper.Frontier.GTargets
