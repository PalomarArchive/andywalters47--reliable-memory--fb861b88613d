module

public import Gacs.Paper.S17.FenceActual
public import Gacs.Paper.Frontier.Dye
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

/-! §17.2. The switch and source premises for every real front attempt come from actual clean observations since the single hit. -/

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

namespace RecoveryWindow.Urgent
variable {e : j.RecoveryWindow} (q : e.Urgent i v a b) {r : Rims j.s} {u : Time}
include q

/-- This works for any true target after the hit, including
a previously lost end and periods with physical vacancies. -/
theorem service_zone (on : k < j.s.Q) (later : v ≤ u)
    (last : stepEnd j.A u ≤ v+60000000*j.s.high) :
    Zone j.A j.issuer (Seventeen.baseAt j.A e.y k) (armed j.A u) (stepEnd j.A u) := by
  have ready : 2*j.A.M.P.upper ≤ v+20*j.s.high :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 20) zero_le) le_add_self
  have area := e.healing_area q.hit q.room
  have seen (y : ℤ) (nearby : |y-Seventeen.baseAt j.A e.y k| ≤ 2*(j.A.M.B:ℤ))
      (s : Time) (since : armed j.A u < s+3*j.A.M.P.upper) (finish : s ≤ stepEnd j.A u) :
      guard j.A.M j.A.h y s true := by
    have after : v+20*j.s.high < s := by
      apply lt_of_add_lt_add_right (a:=3*j.A.M.P.upper)
      rw [add_assoc,show (j.s.high:Time)=j.A.M.P.upper from rfl,←add_mul]
      exact lt_of_le_of_lt (add_le_add later
        (mul_le_mul_of_nonneg_right (by norm_num : (20:Time)+3 ≤ 79) zero_le)) since
    refine (area.testedAt ready ?_ (after.trans_le le_self_add) (finish.trans last)).2
    have bounds : (k:ℤ)*j.M.B ≤ (j.s.Q:ℤ)*j.M.B :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast on.le) (by positivity)
    have pos : 0 ≤ (k:ℤ)*j.M.B := by positivity
    unfold Seventeen.baseAt at nearby
    rw [abs_le,show j.A.M.B = j.M.B from rfl] at nearby
    rw [Set.mem_Icc,add_mul];omega
  have high : 4*j.A.M.P.upper ≤ armed j.A u :=
    (mul_le_mul_of_nonneg_right (by norm_num : (4:Time) ≤ 79) zero_le).trans le_add_self
  refine ⟨j.ground,sharp j.s,high,seen,?_⟩
  intro y n s g k birth
  have pos : j.A.M.P.upper ≤ 4*j.A.M.P.upper :=
    le_mul_of_one_le_left zero_le (by norm_num)
  exact j.sourced_at ((pos.trans high).trans_lt g)
    (seen _ (n.le.trans (by omega)) _ (g.trans_le le_self_add) k) birth

omit q in
/-- Each charged trial lies between the actual Purge and
the end of the warm observation, without needing a receipt. -/
theorem service_time (k₀ : k < r.length) :
    purged j.A u ≤ preparedAt j.A (purged j.A u) k ∧
    testedUntil j.A (purged j.A u) k ≤ j.warmEnd u r :=
  ⟨le_self_add.trans le_self_add, le_self_add.trans
    ((advance_clock j.A (purged j.A u) k).symm.le.trans
      ((Seventeen.earlier _ _ k₀).trans (after_rounds.trans le_self_add)))⟩
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
