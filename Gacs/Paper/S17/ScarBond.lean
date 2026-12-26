module

public import Gacs.Paper.S17.ScarWing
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

/-! §17.2. The tested outer wing gives a real common-period port through every member's prior active read. -/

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
variable {e : j.RecoveryWindow} (q : e.Urgent i v a b)
include q

/-- Carry the two settled dwells of agreement along any actual pair
in the old colony. The assertion includes either orientation and
pending commands. -/
theorem bond (f : funded j.s) (on : k < j.s.Q) {r : Bool}
    (main : MemberRun j.A (Nineteen.place j.s e.y k) a t)
    (peer : MemberRun j.A (near j.A (Nineteen.place j.s e.y k) r) a t)
    (inside : ¬endCell r (j.occupant (Nineteen.place j.s e.y k) t).toHead) :
    Gap15.neighborsAt j.A (Nineteen.place j.s e.y k) r t := by
  let y := Nineteen.place j.s e.y k
  let P := fun c : Config ℤ j.L.S =>
    siblings (j.A.F (c y)).toCell (j.A.F (c (near j.A y r))).toCell r
  refine row_induction (g:=j.h) (a:=a) (b:=t) (grid p.qread j.w j.n) P ?_ ⟨main.first,le_rfl⟩
  intro w h old
  rcases lt_or_ge w b with prior|after
  · have inner : ¬endCell r (j.occupant y w).toHead := by
      change ¬index (j.markAt y w).toHead = _
      change ¬index (j.markAt y t).toHead = _ at inside
      unfold index at inside ⊢
      rw [j.stored f main h.1 h.2,←j.stored f main main.first le_rfl]
      exact inside
    exact ((j.pitch_linkOn on (q.land.base _ ⟨h.1,prior.le⟩).1 r).resolve_left inner).2.1
  exact j.glue_at (r:=r) f (main.until h.1 h.2) (peer.until h.1 h.2)
    (q.land.near.le.trans after) (fun _ z => old _ z)

/-- A continuing old pitch keeps its original address, including
when measured at a genuine endpoint. -/
theorem still_at (f : funded j.s) (on : k < j.s.Q)
    (main : MemberRun j.A (Nineteen.place j.s e.y k) a t) :
    (j.markAt (Nineteen.place j.s e.y k) t).addr.val = (k:ℤ) := by
  have first : a ≤ b := le_self_add.trans q.land.near.le
  have tag := (q.land.base a ⟨le_rfl,first⟩).1.1.2 k on
  have num := (j.registered (main.live a ⟨le_rfl,main.first⟩)).2
  rw [j.stored f main main.first le_rfl]
  rw [←Int.emod_eq_of_lt num.1 num.2]
  exact tag
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
