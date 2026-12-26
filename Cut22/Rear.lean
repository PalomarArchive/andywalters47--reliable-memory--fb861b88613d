module

public import Gacs.Paper.S17.ApertureAdvert
public import Gacs.Paper.S17.GateMeter
public import Cut22.Deaths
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

/-! The stored qualifications of a donor come from one recent read, in which its rear partner was linked and had not
announced its death. -/

@[expose] public section

namespace Gacs.Paper.Contested
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

/-- On the table: a stored donor permission reads a linked rear whose timer has not announced. -/
theorem giver_rear {s : Level} {i : Ten.Input (Control.S s)} {z : Control.D s} {dir : Bool}
    (rule : Follows i z) (g : canGive z.repair dir) :
    observesRear (read i) dir ∧ (i.side dir).2.death.dying = false := by
  have k : z.kind = .member := g.1
  obtain ⟨y,rfl⟩ := rule.on (by rw [k]; decide)
  rw [put_repair] at g
  have deep : 1 < (depthStep i dir).val := g.2.2.2.2.2.2.2.1
  have calm : (if i.center.2.kind = .vac then fun _ => false else watchStep i) dir = false := g.2.2.2.2.2.2.2.2
  have rear : observesRear (read i) dir := by
    by_contra h
    rw [depthStep,ite_eq_right h] at deep
    exact absurd deep (by decide)
  have here : i.center.2.kind ≠ .vac := rear.1.2.1.1
  have there : (i.side dir).2.kind ≠ .vac := rear.1.2.2.1.1
  rw [ite_eq_right here,watchStep,ite_eq_left there] at calm
  exact ⟨rear,calm⟩

variable {p : Design} {d : ℝ} {j : Stage p d} {y : ℤ} {dir : Bool} {u : Time}

/-- On a real history the read is less than two upper dwells old. -/
theorem rear_of_giver (test : viewed j.A y u) (late : j.A.M.P.upper ≤ u)
    (g : canGive (j.fields.repair (j.A.h y u)) dir) :
    ∃ v, v < u ∧ u < v+2*j.A.M.P.upper ∧ j.contact y dir v ∧ ¬endCell dir (j.A.F (j.A.h y v)).toHead ∧
      (j.A.F (j.A.h (Gap15.near j.A y dir) v)).dying.self = false := by
  have live : (j.A.F (j.A.h y u)).kind.live := by
    have m : (j.A.F (j.A.h y u)).kind = .member := g.1
    rw [m]; trivial
  obtain ⟨v,before,lag,made⟩ := recent_input j.ground test live late
  obtain ⟨rear,calm⟩ := giver_rear (j.physical (atTime j.A.h v) y _ made) g
  have adj : (j.readControl y v).adjacent dir = true := rear.1.1
  have site : (j.readControl y v).side dir = j.cell (j.A.h (Gap15.near j.A y dir) v) := Chain.siteAt adj
  refine ⟨v,before,lag,?_,rear.2,?_⟩
  · have pair := rear.1.2
    change siblings (cells (j.readControl y v)).center ((j.readControl y v).side dir).2.repair.toActor.toCell dir at pair
    rw [site] at pair
    exact pair
  · rw [site] at calm
    exact calm

end
end Gacs.Paper.Contested
