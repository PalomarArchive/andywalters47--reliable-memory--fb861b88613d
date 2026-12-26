module

public import Gacs.Paper.S17.RidgeReceipt

/-! §17.2. A restored higher child of this donor must suffer a new physical loss. -/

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

/-- If the charged donor itself supplied the higher neighbor,
their joint cannot fail while both roles remain. The later
exposure therefore supplies an actual second loss, strictly
after the higher contact and by the final opposing read. -/
theorem donated_lost (f : funded j.s) (on : k < j.s.Q) (g : e.shielded m)
    {dir : Bool} (side : if dir then m=k+1 else k=m+1)
    (late : e.u+800000000020*j.s.high ≤ v)
    {w z u : Time} (start : b < t)
    (entry : Restored j.A (Nineteen.place j.s e.y m) (!dir) t w z)
    (next : z ≤ u) (stop : u ≤ v+60000000*j.s.high)
    (parent : MemberRun j.A (Nineteen.place j.s e.y k) a u)
    (lost : ¬Thirteen.paired (Control.cells (j.readControl (Nineteen.place j.s e.y k) u)) dir) :
    ∃ d ∈ Set.Ioc z u, switch j.h (Nineteen.place j.s e.y m) d ∧
      ¬member j.A (Nineteen.place j.s e.y m) d := by
  let x := Nineteen.place j.s e.y m
  obtain ⟨begin₀,got⟩ := q.late_receipt f g late start entry
  have safe := watch_return q.hit q.room (u:=t)
    ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans
      begin₀.le) stop
  have wu := entry.ordered.trans next
  have after := ((q.live g.1 g.2.1).first.trans start.le).trans entry.before.le
  have test (d : Time) (range : d ∈ Set.Icc w u) : guard j.M j.h x d true :=
    safe.checks _ g.1 d ⟨entry.before.le.trans range.1,range.2⟩
  by_contra! no
  have real (y : Time) (date : y ∈ Set.Icc w u) : member j.A x y := by
    rcases le_total y z with first|last
    · exact entry.held _ ⟨date.1,first⟩
    by_contra dead
    obtain ⟨d,zd,dy,sw,bad,_⟩ := firstExit (x:=x) (P:=fun g => (j.A.F g).kind = .member)
      j.ground.regular.right j.ground.regular.finite last
      (entry.held z ⟨entry.ordered,le_rfl⟩) dead
    exact bad (no d ⟨zd,dy.trans date.2⟩ sw)
  exact lost (grant_locked f on g.1 side safe got (parent.during after wu le_rfl)
    ⟨j.ground,wu,real,test⟩)
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
