module

public import Gacs.Paper.S17.ApertureAdvert
public import Gacs.Paper.S17.GateMeter
public import Cont.Deaths

/-! The stored qualifications of a donor come from one recent read, in which its rear partner was linked and had not
announced its death. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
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

end
end Gacs.Paper.SteadyBirth
