module

public import Gacs.Paper.S17.ScarResidue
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

/-! §17.2(2). Reverse the displaced lookup over the paid pre-incident dates, testing the actual old address. -/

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

open Seventeen.Locus
namespace RecoveryWindow.Urgent
variable {e : j.RecoveryWindow} (q : e.Urgent i v a b)
    {u w : Time} (f : funded j.s) (dates : OrderedSurvey j.s u b v) (on : k < j.s.Q)
include q f dates on

set_option maxRecDepth 4096 in
/-- The return needs only the four-percent inspection paid by
the true landing. Throughout its early portion the terminal
address of the actual colony would have to be absent. -/
theorem reverse_gap {o y : ℤ} {r : Bool}
    (route : Approach j.A o (Nineteen.place j.s e.y k) y t r 96)
    (different : o ≠ e.y)
    (clear : Quiet j.s j.L j.h y u (v+60000000*j.s.high))
    (stock : Mature (atCell j.A ⟨y,w⟩) (15000000*j.s.Q))
    (base : Twelve.colony y (atCell j.A ⟨y,w⟩).toHead = o)
    (past : b ≤ w) (last : w ≤ v+60000000*j.s.high)
    {z : Time} (date : u+j.s.high < z) (early : z ≤ u+100000000000*j.s.high) :
    ¬atIndex j.r j.h e.y k z := by
  have late := early.trans dates.room
  have paid := (le_self_add.trans dates.stop).trans past
  obtain ⟨m,g,h,c⟩ := j.quiet_back f (clear.inside le_rfl last) dates.begun
    (last.trans dates.bound) stock base (date.trans_le late) paid
  have back := route.returning c
  have width := q.core.size
  have limit : m+1203*96 ≤ lossJ j.s := by
    unfold lossJ budgetJ
    rw [show attribUnits = 846302829 by decide]
    omega
  have bill : z + oldLag j.s 96 ≤ inspectEnd j.s u := by
    apply (add_le_add_left early _).trans
    unfold inspectEnd oldLag
    push_cast
    rw [add_assoc,←mul_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  obtain ⟨_,eq⟩ := back.occupies (j.protocol f).table j.orders
    (realClock j) (actualPurge j)
    (fun _ g => j.quiet_column (q.before_band f dates on g) dates.begun)
    (fun _ g _ d => j.quiet_see (q.before_band f dates on g) dates.begun d.1 d.2)
    (paid.trans (last.trans dates.bound)) (show 25*96 ≤ j.s.Q by omega)
    h limit date bill le_rfl
  rintro ⟨_,index⟩
  change Twelve.index (atCell j.A ⟨Nineteen.place j.s e.y k,z⟩).toHead = (k:ℤ) at index
  change Nineteen.place j.s e.y k-
    Twelve.index (atCell j.A ⟨Nineteen.place j.s e.y k,z⟩).toHead*j.s.B=o at eq
  apply different
  rw [←eq,index,Nineteen.place]
  ring
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
