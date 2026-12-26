module

public import Gacs.Paper.S17.RidgeOriginal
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

/-! Charge the original lifetime which had to end before the next grant. -/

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
variable {e : j.RecoveryWindow} (q : e.Urgent i v a b) {r : Rims j.s}
include q


/-- In addition to the grant and its paid renewed death, the first
original loss also consumes both fast phases after the landing. -/
theorem original_price (f : funded j.s) (cover : e.contained r)
    (L : 46 ≤ r.L) (R : r.R+46 ≤ j.s.Q) (gap : r.L < r.R)
    {dir : Bool} (edge : mouth (j:=j) r k dir)
    (g : e.shielded m) (side : if dir then m=k+1 else k=m+1)
    (rise : 150002 ≤ (stateRow j.r j.h e.y b m).age.on)
    (late : e.u+800000000020*j.s.high ≤ v)
    (stop : t ≤ e.v) (short : t ≤ b+100000*j.s.high) (seen : e.planted r a t)
    {u w z y s : Time} {d : Bool}
    (bill : FailedGrant j (Nineteen.place j.s e.y m) v t d u w z y s) :
    b+778*j.s.high < t := by
  obtain ⟨r',_,_,paid,mouth',_,before,h,h₀,_,_,past,_,final⟩ :=
    q.original_loss f cover L R gap edge g side rise late stop short seen bill
  have hu := h₀.2.trans_le before.2
  have hw := hu.trans bill.birth.before
  have ht := hw.trans ((le_self_add.trans_lt bill.first).trans
    (bill.endRead.before.trans (le_self_add.trans_lt bill.before)))
  have col := q.standing paid mouth'.protected.1
    ⟨(q.live g.1 g.2.1).first.trans h₀.1.le, ht.le.trans stop⟩ past
  have first := last_margin (col.during (q.live g.1 g.2.1).first h₀.1.le le_rfl)
    (q.fresh_death g.1 g.2.1).ge final
  rw [show (778:Time)=260+260+258 by norm_num,add_mul,add_mul,←add_assoc,←add_assoc]
  exact (add_lt_add_left ((add_lt_add_left (first.trans hw) _).trans
    (bill.first.trans bill.endRead.before)) _).trans bill.before
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
