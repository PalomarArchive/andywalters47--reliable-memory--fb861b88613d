module

public import Gacs.Paper.S17.PatchShield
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

/-! §17.2 input isolated for the §16.4 clock. No unbroken work history is assumed across the island. -/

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

/-- Reestablish one ordinary full colony for two lower observation
dwells. This obligation is local to a genuine injury after the
committed start, with an actual pre-injury colony, a clean period
afterward and the proved, surviving ordinary interior. The later
persistence and the clock are consequences, not hypotheses here. -/
def Relight :=
  ∀ {i v a b}, Core j.s i → e.impact v → e.Landing i v a b →
    v+60000000*j.s.high < e.v →
    j.pitchGuard e.y (v+20*j.s.high) (v+60000000*j.s.high) →
    (∀ w ∈ Set.Icc a (v+60000000*j.s.high),
      j.StripOn e.y i 100000000 w ∧ j.belowAtOn e.y i w) →
    ∃ r, v+200*j.s.high ≤ r ∧ r+2*j.s.high ≤ v+60000000*j.s.high ∧
      ∀ w ∈ Set.Ico r (r+2*j.s.high), wholeOn j.r j.h e.y w

/-- With that single recovery input the full clock trajectory
continues past the island, through the first threatened cut. -/
theorem after_recovery {u : Time} (back : e.Relight)
    (f : funded j.s) (c : Core j.s i)
    (origin : u+2*j.s.high = e.u)
    (shield : j.cleanStrip e.y i 1000000000 u e.v)
    (hit : e.impact v) (q : e.Landing i v a b)
    (late : v+60000000*j.s.high < t) (stop : t ≤ e.v)
    (early : ∀ w ∈ Set.Ico e.u t, j.belowAtOn e.y i w) (still : Shift.back = 0 := by rfl) :
    j.fullReading e.y i t := by
  let endAt := v+60000000*j.s.high
  have room : endAt < e.v := late.trans_le stop
  have safe := e.after_impact hit le_rfl room.le
  have segment := q.survives f c origin shield
    ⟨q.drySide.le.trans le_self_add,room.le⟩ le_rfl
    (fun w h => early w ⟨h.1,h.2.trans late⟩)
  have prior (w : Time) (g : w ∈ Set.Icc a endAt) : j.belowAtOn e.y i w := by
    rcases le_total w b with l|l
    · exact (q.base w ⟨g.1,l⟩).2
    exact early w ⟨q.starts.trans l,g.2.trans_lt late⟩
  obtain ⟨r,start,past,whole⟩ :=
    back c hit q room safe (fun w h => ⟨(segment w h).1,prior w h⟩)
  have start := (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num : (20:Time) ≤ 200) zero_le) v).trans start
  have ur := hit.1.le.trans (le_self_add.trans start)
  exact continue_full f c (fun w h l => (whole w ⟨h.1,l⟩).still still) (e.after_impact hit start stop)
    (past.trans late.le) (fun w g => early w ⟨ur.trans g.1,g.2⟩)

end RecoveryWindow

end Stage

end
end Gacs.Paper.Frontier
