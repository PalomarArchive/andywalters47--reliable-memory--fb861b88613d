module

public import Mine.WholeReset
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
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

/-! A late strike meets a completely cold row, both true ends
included, with no assumption on what sits outside the ends. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {i k : ℕ} {a b t v : Time}

namespace RecoveryWindow
variable (e : j.RecoveryWindow)

theorem pre_reset_whole (q : e.Landing i v a b)
    (prefixRow : e.u < b → e.previous b)
    (late : e.u+800000000020*j.s.high ≤ v) (on : k < j.s.Q)
    (good : t ∈ Set.Icc a b) : j.standby e.y k t := by
  have wait₀ : e.u+800000000000*j.s.high ≤ b := by
    apply le_of_add_le_add_right (a:=20*j.s.high)
    rw [add_assoc,←add_mul,show (800000000000:Time)+20=800000000020 by norm_num]
    exact late.trans q.room
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  obtain ⟨z,h,run⟩ := prefixRow
    ((lt_add_of_pos_right _ (mul_pos (by norm_num) pos)).trans_le wait₀)
  apply run.reset_whole on _ good.2
  apply le_of_add_le_add_right (a:=2*j.s.high)
  rw [add_right_comm,h]
  exact wait₀.trans (q.near.ge.trans (add_le_add_left good.1 _))

#print axioms pre_reset_whole
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
