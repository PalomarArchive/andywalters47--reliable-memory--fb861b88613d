module

public import Gacs.Paper.S17.RidgeSource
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

/-! §17.2. The last service read of a dying exterior pitch. -/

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

/-- Any loss from a retained interior lip after Watch-depth
has arrived must charge a complete Die and a real exposed face
on the side of the damage. Neither Purge nor Finish can do it. -/
theorem ridge_departure_at {dir : Bool} (f : funded j.s) (cover : e.contained r)
    (edge : mouth (j:=j) r k dir) (stop : t ≤ e.v)
    (age : (stateRow j.r j.h e.y t k).doomed = true →
      (stateRow j.r j.h e.y t k).age.val + 2*j.s.Q < j.s.U) (seen : e.planted r a t)
    (late : a+44*j.s.high ≤ t) {w : Time}
    (act : PhysicalRead j.A (Nineteen.place j.s e.y k) t w)
    (lost : ¬member j.A (Nineteen.place j.s e.y k) w) :
    let u := j.readControl (Nineteen.place j.s e.y k) t
    u.center.2.death.dying = true ∧ u.center.2.death.wait.val = 1 ∧
    u.center.2.decaying = true ∧ Control.unsheltered (Control.cells u) dir := by
  let y := Nineteen.place j.s e.y k
  have date : t ∈ Set.Icc a e.v := ⟨le_self_add.trans late,stop⟩
  have ext := edge.protected.1
  have m := (seen k ext t ⟨date.1,le_rfl⟩).1
  have wall := q.ridge_depth f cover edge stop seen late
  have k₀ : (j.readControl y t).center.2.kind = .member := m
  rcases departure (j.physical (atTime j.h t) y _ act.called) m lost with
    ⟨done,mark⟩|⟨die,wait,why⟩
  · have young := age mark
    have size := q.core.size
    have last : (stateRow j.r j.h e.y t k).age.val = j.s.U-1 := done.1
    omega
  refine ⟨die,wait,?_⟩
  rcases why with ⟨side,blocked,_,thin|old|⟨mark,final⟩⟩|⟨hot,side,g⟩
  · by_cases s : side = dir
    · subst side
      exact (wall.2.not_ge thin).elim
    have e : side = !dir := by revert s;cases side <;> cases dir <;> decide
    subst side
    exact (blocked wall.1).elim
  · exact (old k₀).elim
  · have young := age mark
    change j.s.U-2*j.s.Q < (stateRow j.r j.h e.y t k).age.val at final
    omega
  by_cases s : side = dir
  · subst side; exact ⟨hot,g⟩
  have e : side = !dir := by revert s;cases side <;> cases dir <;> decide
  subst side
  exact (g.2.1 wall.1.1).elim

/-- The original early window supplies this age bound. -/
theorem ridge_departure {dir : Bool} (f : funded j.s) (cover : e.contained r)
    (edge : mouth (j:=j) r k dir) (stop : t ≤ e.v)
    (short : t ≤ b+100000*j.s.high) (seen : e.planted r a t)
    (late : a+44*j.s.high ≤ t) {w : Time}
    (act : PhysicalRead j.A (Nineteen.place j.s e.y k) t w)
    (lost : ¬member j.A (Nineteen.place j.s e.y k) w) :
    let u := j.readControl (Nineteen.place j.s e.y k) t
    u.center.2.death.dying = true ∧ u.center.2.death.wait.val = 1 ∧
    u.center.2.decaying = true ∧ Control.unsheltered (Control.cells u) dir :=
  q.ridge_departure_at f cover edge stop
    (q.ridge_dry cover edge.protected.1 ⟨le_self_add.trans late,stop⟩ short seen)
    seen late act lost
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
