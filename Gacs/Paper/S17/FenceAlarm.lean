module

public import Gacs.Paper.S17.FenceWarm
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

/-! §17.2. The actual 67-dwell exterior test depends only on a very early unresolved thaw. -/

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
variable {e : j.RecoveryWindow}

/-- The thaw exception for the longer observation is confined
to short gaps between the first stamp and a true strike. -/
def earlyPin (e : j.RecoveryWindow) (v b : Time) (k : ℕ) :=
  v < e.u+2834*j.s.high ∧ e.shielded k ∧ ¬e.wing k ∧
    (stateRow j.r j.h e.y b k).doomed = true ∧
    (stateRow j.r j.h e.y b k).age.on < 243 ∧
    (stateRow j.r j.h e.y b k).frozen.val ≠ 0 ∧
    (j.cell (j.h (Nineteen.place j.s e.y k) b)).2.thawWait.val ≤ 89

/-- The spatial problem concerns exactly this interval of
possibly missing pitches. Off-grid bases are included. -/
def opening (e : j.RecoveryWindow) (r : Rims j.s) :=
  Set.Ico (Nineteen.place j.s e.y r.L) (Nineteen.place j.s e.y r.R)

namespace Urgent
variable (q : e.Urgent i v a b)
include q

/-- A clean exposed wing or a protected shoulder outside the
early exception remains occupied for the whole Watch test. -/
theorem warm_column (_f : funded j.s) (g : e.shielded k) (_off : ¬e.earlyPin v b k) :
    MemberRun j.A (Nineteen.place j.s e.y k) a (v+67*j.s.high) := by
  have old := q.live g.1 g.2.1
  have stop : v+67*j.s.high ≤ e.v := le_trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _) q.room.le
  refine ⟨j.ground,(old.first.trans q.land.drySide.le).trans le_self_add,?_,
    fun _ h => q.tested g.1 g.2.1 h.1 (h.2.trans stop)⟩
  intro t h
  rcases le_total t b with early|later
  · exact old.live t ⟨h.1,early⟩
  by_contra loss
  exact loss (q.no_loss g.1 g.2.1 later (h.2.trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)))
end Urgent
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
