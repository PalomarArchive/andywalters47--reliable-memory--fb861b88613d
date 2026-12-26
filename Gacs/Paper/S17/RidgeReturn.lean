module

public import Gacs.Paper.S17.RidgeChild

/-! §17.2. Disjunction for any removal of a second exterior pitch. -/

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

/-- If a breached lip had a clean, previously reset inward
neighbor, the positive return was a genuine member installation.
It either came from the opposite side, or the installed child
died again after the very observation that marked its donor. -/
theorem breach_price (f : funded j.s) (late : e.u+800000000020*j.s.high ≤ v)
    (on : k < j.s.Q) (g : e.shielded m) (inside : recessed j.s 44 m)
    {dir : Bool} (side : if dir then m=k+1 else k=m+1)
    (stop : t ≤ v+60000000*j.s.high) (hit : e.breach k dir a b t) :
    ∃ z < t, ∃ u w d, v+67*j.s.high < u ∧
      Restored j.A (Nineteen.place j.s e.y m) d u w z ∧
      (d = dir ∨ ∃ s ∈ Set.Ioo z t, switch j.h (Nineteen.place j.s e.y m) s ∧
        ¬member j.A (Nineteen.place j.s e.y m) s) := by
  have step : near j.A (Nineteen.place j.s e.y k) dir = Nineteen.place j.s e.y m := by
    cases dir
    · change k=m+1 at side
      subst k
      exact (j.pitch_next _ _).2
    change m=k+1 at side
    subst m
    exact (j.pitch_next _ _).1
  obtain ⟨h,_,act,_,parent,_,_,_,open',z,dates,_,pair,high⟩ := hit
  have bill := loaded_port (j:=j) pair high
  rw [step] at bill
  have later : b < z := by
    by_contra! old
    have low := e.pre_reset q.land q.prefixRow late inside ⟨dates.1,old⟩
    exact bill.ne' low.1
  have end' := dates.2.trans act.before
  have kept := q.live g.1 g.2.1
  have ready : j.M.P.upper ≤ b := by
    have d := q.land.near
    rw [two_mul] at d
    exact le_self_add.trans (le_add_self.trans d.le)
  have safe := e.pre_reset q.land q.prefixRow late inside ⟨kept.first,le_rfl⟩
  obtain ⟨u,w,d,start,entry⟩ := loaded_grant (j:=j) f ready
    (kept.live _ ⟨kept.first,le_rfl⟩) safe.1 later.le
    (fun _ l => q.tested g.1 g.2.1 (kept.first.trans l.1)
      (l.2.trans (end'.le.trans (stop.trans q.room.le)))) bill
  refine ⟨z,end',u,w,d,(q.late_receipt f g late start entry).1,entry,?_⟩
  by_cases eq : d = dir
  · exact Or.inl eq
  have dual : d = !dir := by revert eq;cases d <;> cases dir <;> decide
  subst d
  obtain ⟨s,ls,sw,dead⟩ := q.donated_lost f on g side late start entry
    dates.2.le (act.before.le.trans stop) parent open'.2.1
  exact Or.inr ⟨s,⟨ls.1,ls.2.trans_lt act.before⟩,sw,dead⟩
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
