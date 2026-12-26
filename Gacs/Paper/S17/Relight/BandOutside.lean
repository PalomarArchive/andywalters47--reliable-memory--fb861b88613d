module

public import Gacs.Paper.S17.Relight.BandWatch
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

/-! §17.2. Use the two monitored faces of any strike band for the physical risk in BandGoal. -/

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


/-- The two actual guards at the faces suffice for every exterior pitch.
No strong regularity assumption in the struck part is required. -/
theorem through_slots : BudgetMouth := by
  intro p d j e i v a b t r q f lane time test k side c date
  have stop := time.trans q.room.le
  let P := fun c : Config ℤ j.L.S => ∀ l, flank (j:=j) r l →
    let z := j.A.F (c (Nineteen.place j.s e.y l))
    z.kind = .member ∧ z.age.on < j.s.U-1
  suffices h : P (atTime j.h c) from h k side
  refine row_induction (g:=j.h) (a:=a) (b:=c) (grid p.qread j.w j.n)
    P ?_ ⟨date.1,le_rfl⟩
  intro w h old l pos
  rcases le_or_gt w b with early|later
  · exact q.start_row pos.1 ⟨h.1,early⟩
  have present := h.2.trans date.2
  have last := present.trans stop
  have short := present.trans time
  have seen (n : ℕ) (z : flank (j:=j) r n) (u : Time) (p : u ∈ Set.Ico a w) :
      e.durable n u := old u p n z
  exact q.monitored f lane.cover lane.l lane.h pos later last short seen
    (fun k dir e u z a b => test k dir e u z a (b.trans present))

/-- In particular both checks suffice through the first observation. -/
theorem safe_outside : MouthGoal := by
  intro p d j e i v a b t r q f L R cover _ time test
  exact through_slots q f ⟨L,R,cover⟩
    (time.trans (add_le_add q.land.drySide.le
      (mul_le_mul_of_nonneg_right (by norm_num) zero_le))) test
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
