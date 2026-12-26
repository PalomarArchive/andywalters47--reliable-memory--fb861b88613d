module

public import Mine.TracesDepth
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

/-! The new support rule gives `Lends`: a read of a neighbour on its last count never raises the stored depth. -/

@[expose] public section

namespace Gacs.Paper.Control
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open Eleven Twelve Thirteen Fourteen Seventeen
variable {s : Level} {i : Ten.Input (S s)} {d : D s}

/-- A deep output read an observed rear, and if that rear was on its last count the reader was as deep before. -/
theorem Follows.kept (a : Follows i d) (l : d.kind.live) (j : Bool) (deep : 1 < (d.repair.depth j).val) :
    observesRear (read i) j ∧
      (lastCount (i.side j).2 → (d.repair.depth j).val ≤ (i.center.2.depth j).val) := by
  have old := (a.watch l j).1
  have rear : observesRear (read i) j := by
    by_contra no
    rw [Thirteen.watch,ite_eq_right no] at old
    exact absurd (deep.trans_le old) (by decide)
  refine ⟨rear,fun spent => ?_⟩
  obtain ⟨x,rfl⟩ := a.on l.1
  rw [put_repair]
  change (depthStep i j).val ≤ _
  unfold depthStep
  rw [ite_eq_left rear,ite_eq_left spent]
  exact min_le_left _ _
end Gacs.Paper.Control

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} (j : Stage p d)

theorem left_one {q : ℕ} {z : Timer q} (big : 1 < q) (h : Fourteen.left z = 1) : z.dying = true ∧ z.wait.val = 1 := by
  unfold Fourteen.left at h
  cases dy : z.dying
  · rw [dy] at h
    simp only [Bool.false_eq_true,ite_false] at h
    omega
  · rw [dy] at h
    simp only [ite_true,zero_add] at h
    split at h
    · omega
    · exact ⟨rfl,h⟩

theorem rule_lends {x : ℤ} {u t : Time} {dir : Bool} (_ : viewed j.A x t) (made : producedAt j.A x u t)
    (live : (atCell j.A ⟨x,t⟩).kind.live) (deep : 1 < depthAt j.A x t dir)
    (spent : j.dieLeft (near j.A x dir) u = 1) : depthAt j.A x t dir ≤ depthAt j.A x u dir := by
  have act : Control.Follows (j.readControl x u) (j.cell (j.A.h x t)).2 := j.physical (atTime j.A.h u) x _ made
  have got := act.kept live dir deep
  have port : ((j.readControl x u).side dir).2 = (j.cell (j.A.h (near j.A x dir) u)).2 := (nearby got.1.1.1).2
  refine got.2 ?_
  rw [port]
  exact left_one (by decide) spent
end
end Gacs.Paper.Frontier.Stage
#print axioms Gacs.Paper.Frontier.Stage.rule_lends
