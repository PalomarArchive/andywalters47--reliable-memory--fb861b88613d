module

public import Gacs.Paper.S17.ApertureService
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

/-! §17.2. Schedule the crossing after the last nonmember-age clearance within the original retained interval. -/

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

variable {r : Rims j.s}

/-- The delayed service leaves 15 upper periods of slack even
from the earlier of the two possible landing dates. -/
theorem charged_middle (L : 0 < r.L) (R : r.R < j.s.Q) :
    j.warmEnd (v+45490*j.s.high) r ≤ v+99965*j.s.high := by
  have size : (r.length : Time) ≤ 21 := by
    have width : r.length ≤ 21 := r.middle L R
    exact_mod_cast width
  have s : r.length ≤ 21 := r.middle L R
  rw [warmEnd,serviceTail,ite_eq_left s]
  change v+45490*j.s.high+5700*j.s.high+
    (r.length : Time)*(2174*j.s.high)+2772*j.s.high+(179*j.s.high+170*j.s.high) ≤ _
  calc
    _ ≤ v+45490*j.s.high+5700*j.s.high+
         21*(2174*j.s.high)+2772*j.s.high+(179*j.s.high+170*j.s.high) := by gcongr
    _ = _ := by ring

namespace RecoveryWindow.Urgent
variable {e : j.RecoveryWindow} (q : e.Urgent i v a b)
include q

/-- Both the physical retention proof and nonmember-age proof
cover the same actual service stop in a two-sided strip. -/
theorem middle_dates (L : 0 < r.L) (R : r.R < j.s.Q) :
    j.warmEnd (v+45490*j.s.high) r ≤ b+100000*j.s.high ∧
    j.warmEnd (v+45490*j.s.high) r ≤ v+60000000*j.s.high := by
  constructor
  · apply le_trans (charged_middle L R)
    apply le_trans (add_le_add_left q.land.room _)
    rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  exact le_trans (charged_middle L R)
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)

end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier

