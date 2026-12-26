module

public import Gacs.Paper.S17.Relight.RepeatGoal

/-! §17.2. §17.2. Charge a failed replacement to two distinct real departures. -/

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



namespace Spread
variable {u w z : Time} {dir : Bool} {n : ℕ}


/-- An old unstruck member was alive before the grant and had
to be absent at the grant read. The new member then left at a
later physical switch, even if the old one had left much earlier. -/
theorem twoLosses (q : e.Urgent i v a b) (f : funded j.s)
    (on : m < j.s.Q) (clear : ¬e.scar m)
    {y s h : Time} (within : h ≤ start j v)
    (bill : FailedGrant j (Nineteen.place j.s e.y m) v h dir u w z y s) :
    twice e v a := by
  let x := Nineteen.place j.s e.y m
  have old := q.live on clear
  have bu : b < u := (q.land.drySide.le.trans le_self_add).trans_lt bill.paid
  have dark := (bill.birth.born.issued (bill.birth.held _ ⟨le_rfl,bill.birth.ordered⟩)
    (j.protocol f).heal).1
  have inactive : ¬member j.A x u := fun m => Kind.noConfusion (dark.symm.trans m)
  obtain ⟨c,bc,cu,sw,lost,hist⟩ := firstExit (x:=x) (P:=fun v => (j.A.F v).kind = .member)
    j.ground.regular.right j.ground.regular.finite bu.le
    (old.live _ ⟨old.first,le_rfl⟩) inactive
  have ws := bill.birth.ordered.trans_lt bill.meet
  obtain ⟨d₀,wd,ds,step,gone,stayed⟩ := firstExit (x:=x) (P:=fun v => (j.A.F v).kind = .member)
    j.ground.regular.right j.ground.regular.finite ws.le
    (bill.birth.held _ ⟨le_rfl,bill.birth.ordered⟩) bill.lost
  have stop : s ≤ start j v := le_self_add.trans (bill.before.le.trans within)
  exact ⟨m,on,clear,u,⟨c,⟨old.first.trans_lt bc,cu⟩,sw,lost,b,old.first,bc,
    fun _ h => hist _ h.1 h.2⟩,d₀,⟨bill.birth.before.trans wd,ds.trans stop⟩,step,
    gone,w,bill.birth.before.le,wd,fun _ h => stayed _ h.1 h.2⟩

end Spread
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
