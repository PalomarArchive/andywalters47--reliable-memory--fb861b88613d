module

public import Gacs.Paper.S17.PatchPair
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! §20.2. Silent expiry must face a whole, structurally healthy date after healing. -/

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
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

namespace RecoveryWindow
variable (e : j.RecoveryWindow)

/-- One hundred million dwells inside the undamaged half is
well inside the observation interval and later than all allowed
healing effects from any preceding hit. -/
theorem internal_read (c : Core j.s i) (b : Time) :
    middleRead j.s b (b+100000000*j.s.high) := by
  constructor
  · exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  rw [add_assoc,←add_mul,halfRead]
  have size : 100000000+3 ≤ (j.s.Q:Time) := by
    exact_mod_cast (show 100000000+3 ≤ j.s.Q from
      le_trans (by decide : 100000000+3 ≤ 100000000000) c.size)
  exact add_le_add_right (mul_le_mul_of_nonneg_right size zero_le) _

theorem internal_full (c : Core j.s i) (clean : secured j.s j.L j.h e.y b)
    (step : e.costed i (b+100000000*j.s.high)) :
    rowOn j.r j.h e.y (b+100000000*j.s.high) := by
  by_contra gone
  obtain ⟨v,hit,seen,close⟩ := step.2.2 gone
  have q := internal_read c b
  obtain ⟨_,y,site,_,bad⟩ := hit
  refine clean v ?_ (seen.trans q.2) ⟨y,site,bad⟩
  by_contra! old
  have late := close.trans (add_le_add_left old (60000000*j.s.high))
  rw [add_assoc,←add_mul] at late
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  exact late.not_gt (add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) pos) _)

end RecoveryWindow

end Stage

end
end Gacs.Paper.Frontier
