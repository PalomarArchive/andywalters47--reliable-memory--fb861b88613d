module

public import Gacs.Paper.S17.ScarOuter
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

/-! §17.2. Localize all losses to the damaged interval or a short side reaching the true end. -/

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

/-- A shoulder is out of the strike if it has an ordinary clear
prefix long enough for old thaw credit, or lies on a clear wing. -/
def shielded (e : j.RecoveryWindow) (k : ℕ) :=
    k < j.s.Q ∧ ¬e.scar k ∧ (e.wing k ∨ Stage.inside j.s k delta)

namespace Urgent
variable (q : e.Urgent i v a b)
include q

/-- A tested interior strip through the incident has no old pulse
after the complete physical thaw. The first two settled dwells
are included in this budget. -/
theorem no_pin (long : e.u+2834*j.s.high ≤ v) (inset : Stage.inside j.s k Twelve.reach) :
    (stateRow j.r j.h e.y b k).frozen.val = 0 := by
  have wait₀ : e.u+2814*j.s.high ≤ b := by
    apply le_of_add_le_add_right (a:=20*j.s.high)
    rw [add_assoc,←add_mul,show (2814:Time)+20=2834 by norm_num]
    exact long.trans q.land.room
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  obtain ⟨z,h,run⟩ := q.prefixRow
    ((lt_add_of_pos_right _ (mul_pos (by norm_num) pos)).trans_le wait₀)
  refine run.thawed inset (le_trans ?_ wait₀)
  change z + (((21:ℕ):Time)*tau (128+1) j.s.high+((42:ℕ):Time)*tau 1 j.s.high) ≤ _
  apply add_le_add (le_self_add.trans h.le)
  apply le_of_eq
  unfold tau
  norm_num
  ring

/-- Continuous physical life on each selected clear shoulder
includes both of the first two post-strike observations. -/
theorem protected_column (_f : funded j.s) (_long : e.u+2834*j.s.high ≤ v)
    (g : e.shielded k) :
    MemberRun j.A (Nineteen.place j.s e.y k) a (v+22*j.s.high) := by
  have old := q.live g.1 g.2.1
  have stop : v+22*j.s.high ≤ e.v := le_trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _) q.room.le
  refine ⟨j.ground,(old.first.trans q.land.drySide.le).trans le_self_add,?_,
    fun _ h => q.tested g.1 g.2.1 h.1 (h.2.trans stop)⟩
  intro t h
  rcases le_total t b with early|later
  · exact old.live t ⟨h.1,early⟩
  exact q.no_loss g.1 g.2.1 later (h.2.trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _))

end Urgent
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
