module

public import Gacs.Paper.S17.RidgeStay
public import Gacs.Paper.S17.RidgeReturn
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

/-! §17.2. An opposite-side grant is charged on exactly the same terms as the old donor's own grant. -/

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

/-- A neighbor granted from either side has to disappear again
after a genuine later meeting with the old continuous lip if that
lip is to read the port unjoined. -/
theorem arrival_lost (f : funded j.s) (g : e.shielded m)
    {dir donor : Bool} (side : if dir then m=k+1 else k=m+1)
    (late : e.u+800000000020*j.s.high ≤ v)
    {w z u : Time} (start : b < t)
    (entry : Restored j.A (Nineteen.place j.s e.y m) donor t w z)
    (next : z ≤ u) (stop : u ≤ v+60000000*j.s.high)
    (parent : MemberRun j.A (Nineteen.place j.s e.y k) a u)
    (hit : Thirteen.paired (Control.cells (j.readControl (Nineteen.place j.s e.y k) z)) dir)
    (lost : ¬Thirteen.paired (Control.cells (j.readControl (Nineteen.place j.s e.y k) u)) dir) :
    ∃ d ∈ Set.Ioc z u, switch j.h (Nineteen.place j.s e.y m) d ∧
      ¬member j.A (Nineteen.place j.s e.y m) d := by
  let x := Nineteen.place j.s e.y m
  obtain ⟨begin₀,_⟩ := q.late_receipt f g late start entry
  have safe := watch_return q.hit q.room (u:=t)
    ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans
      begin₀.le) stop
  have wu := entry.ordered.trans next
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
  obtain ⟨count,dim⟩ := wake_dates f wu (safe m g.1) entry.before
    entry.short entry.born (real w ⟨le_rfl,wu⟩)
  have late₀ : a+2*j.A.M.P.upper ≤ w := q.land.near.le.trans (start.le.trans entry.before.le)
  have step : near j.A (Nineteen.place j.s e.y k) dir = x := by
    cases dir
    · change k=m+1 at side
      subst k
      exact (j.pitch_next _ _).2
    change m=k+1 at side
    subst m
    exact (j.pitch_next _ _).1
  apply lost
  refine seam_locked (r:=dir) (t:=w) f parent ?_ late₀ ?_ ?_ ?_ ⟨entry.ordered,next⟩ hit
  · rw [step]
    exact ⟨j.ground,wu,real,test⟩
  · rw [step]
    exact entry.started
  · rw [step]
    exact count
  rw [step]
  exact dim

end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
