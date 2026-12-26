module

public import Gacs.Paper.S17.Relight.ChargeCause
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

/-! §17.2. First breach of the retained exterior at a real dated call. -/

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


namespace Urgent
variable (q : e.Urgent i v a b)
include q


variable {r : Rims j.s}

/-- If a pitch is missing after the whole exterior has been held,
read the actual cause against that intact exterior. The read can
precede the switch. It is still late enough for the rear depth. -/
theorem first_charge (f : funded j.s) (lane : e.Lane r)
    (ext : flank (j:=j) r k) (later : b < t) (stop : t ≤ e.v)
    (seen : ∀ n, flank (j:=j) r n → ∀ c ∈ Set.Ico a t,
      member j.A (Nineteen.place j.s e.y n) c)
    (lost : ¬member j.A (Nineteen.place j.s e.y k) t) :
    e.firstCharge r v a t := by
  let y := Nineteen.place j.s e.y k
  have inside := (lane.cover _ ext.1 ext.2).2.1
  have ab := (q.live ext.1 inside).first
  obtain ⟨w,bw,wt,sw,bad,_⟩ := firstExit (x:=y)
    (P:=fun z => (j.A.F z).kind = .member)
    j.ground.regular.right j.ground.regular.finite later.le
    (q.start_row ext.1 ⟨ab,le_rfl⟩).1 lost
  have late : v+109*j.s.high < w := by
    by_contra! early
    exact bad ((q.holdsOutside ext.1 inside).live _ ⟨ab.trans bw.le,early⟩)
  have safe := q.tested ext.1 inside (ab.trans bw.le) (wt.trans stop)
  obtain ⟨u,read,_⟩ := outgoing (x:=y) bw safe sw
    (fun _ h => seen k ext _ ⟨ab.trans h.1,h.2.trans_le wt⟩)
  have ready : a+42*j.s.high ≤ u := by
    apply le_of_add_le_add_right (a:=j.s.high)
    rw [add_assoc,show 42*j.s.high+j.s.high=43*j.s.high by ring]
    have av := ab.trans q.land.drySide.le
    exact (add_le_add av (mul_le_mul_of_nonneg_right (by norm_num) zero_le)).trans
      (late.le.trans read.short.le)
  have deep : a+44*j.s.high ≤ u := by
    apply le_of_add_le_add_right (a:=j.s.high)
    rw [add_assoc,show 44*j.s.high+j.s.high=45*j.s.high by ring]
    have av := ab.trans q.land.drySide.le
    exact (add_le_add av (mul_le_mul_of_nonneg_right (by norm_num) zero_le)).trans
      (late.le.trans read.short.le)
  have ut := read.before.trans_le wt
  have prev : e.exterior r a u := fun n side z d => seen n side z ⟨d.1,d.2.trans_lt ut⟩
  exact ⟨k,ext,w,⟨late,wt⟩,sw,bad,
    fun n side z h => seen n side z ⟨h.1,h.2.trans_le wt⟩,u,ready,prev,read,
    q.charge_for f lane ext (ut.le.trans stop) prev deep read bad⟩
end Urgent
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
