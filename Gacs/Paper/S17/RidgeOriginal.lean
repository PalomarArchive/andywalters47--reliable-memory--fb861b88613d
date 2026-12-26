module

public import Gacs.Paper.S17.RidgeTrim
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

/-! §17.2. The grant that paid the second retreat must follow a real, fully priced earlier loss. -/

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


/-- Before a formerly protected pitch can receive any grant, it must
already have lost its own original occupant. Trim one pitch of the
window to charge that first death on its actual exterior. -/
theorem original_loss (f : funded j.s) (cover : e.contained r)
    (L : 46 ≤ r.L) (R : r.R+46 ≤ j.s.Q) (gap : r.L < r.R)
    {dir : Bool} (edge : mouth (j:=j) r k dir)
    (g : e.shielded m) (side : if dir then m=k+1 else k=m+1)
    (rise : 150002 ≤ (stateRow j.r j.h e.y b m).age.on)
    (late : e.u+800000000020*j.s.high ≤ v)
    (stop : t ≤ e.v) (short : t ≤ b+100000*j.s.high) (seen : e.planted r a t)
    {u w z y s : Time} {d : Bool}
    (bill : FailedGrant j (Nineteen.place j.s e.y m) v t d u w z y s) :
    ∃ r' : Rims j.s, 46 ≤ r'.L ∧ r'.R + 46 ≤ j.s.Q ∧ e.contained r' ∧
      mouth (j:=j) r' m dir ∧ e.collapse r' m a b u := by
  obtain ⟨r',l,h,paid,mouth',contained⟩ := advance_rim cover L R gap g edge side
  let x := Nineteen.place j.s e.y m
  have start := q.live g.1 g.2.1
  have bu : b < u := (q.land.drySide.le.trans le_self_add).trans_lt bill.paid
  have ut := (bill.birth.before.trans_le bill.birth.ordered).trans
    (bill.meet.trans (lt_of_le_of_lt le_self_add bill.before))
  have dark := (bill.birth.born.issued (bill.birth.held _ ⟨le_rfl,bill.birth.ordered⟩)
    (j.protocol f).heal).1
  have inactive : ¬member j.A x u := fun m => Kind.noConfusion (dark.symm.trans m)
  obtain ⟨c,bc,cu,_,lost,hist⟩ := firstExit (x:=x) (P:=fun v => (j.A.F v).kind = .member)
    j.ground.regular.right j.ground.regular.finite bu.le
    (start.live _ ⟨start.first,le_rfl⟩) inactive
  have ct := cu.trans ut.le
  have prior (n : ℕ) (pos : flank (j:=j) r' n) (i : Time) (date : i ∈ Set.Ico a c) :
      e.durable n i := by
    rcases contained n pos with eq|ok
    · subst n
      rcases le_total i b with pre|post
      · exact q.start_row g.1 ⟨date.1,pre⟩
      have run : MemberRun j.A x b i :=
        ⟨j.ground,post,fun _ h => hist _ h.1 (h.2.trans_lt date.2),
          fun _ h => q.tested g.1 g.2.1 (start.first.trans h.1)
            (h.2.trans (date.2.le.trans (ct.trans stop)))⟩
      exact ⟨hist _ post date.2,q.ridge_age g.1 g.2.1 run
        (date.2.le.trans (ct.trans short)) rise⟩
    exact seen n ok i ⟨date.1,date.2.le.trans ct⟩
  obtain ⟨s₀,z,h₀,time,act,dead,_,hot,wait,flag,_⟩ :=
    q.ridge_breach f paid mouth' l h late bc.le (ct.trans stop) (ct.trans short) prior lost
  have bound := act.before.trans_le z.2
  exact ⟨r',l,h,paid,mouth',s₀,⟨z.1,z.2.trans cu⟩,h₀,⟨time.1,act.before⟩,act,dead,
    fun n h u v => prior n h u ⟨v.1,v.2.trans_lt bound⟩,flag,
    final_bill (j:=j) (x:=x) (u:=h₀) hot wait⟩

end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
