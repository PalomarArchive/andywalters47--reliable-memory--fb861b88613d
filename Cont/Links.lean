module

public import Cont.Outcome

/-! **A captured row stands during its stretch.** Between two captures of an undamaged whole row lies a high row; so from a capture with a
present word up to the high end of the stretch the base stands, at every visible date. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open Gacs.Paper.Frontier.Stage.Pending Gacs.Paper.Frontier.Stage.Ballot Gacs.Paper.Frontier.WorkBand Gacs.Paper.Frontier.WorkBand.Cycle
open scoped Classical ENNReal
noncomputable section

theorem reserve_of_clear {p : Design} {d : ℝ} {j : Stage p d} {z : ℤ} {u T b : Time} (clear : j.clearBand z u T)
    (l : u+56000001*j.s.high ≤ b) (h : b ≤ T) : Nineteen.reserve j.s j.L j.h z b := by
  rintro v v1 v2 ⟨y,⟨y1,y2⟩,bad⟩
  refine clear y ?_ v ?_ (v2.trans (add_le_add_left h _)) bad
  · have b0 : (0:ℤ) ≤ j.s.next.B := by positivity
    unfold Ten.lo Ten.pad at y1
    unfold Ten.hi Ten.pad at y2
    simp only [Bool.false_eq_true,ite_false] at y1 y2
    unfold Stage.reach
    omega
  · exact (lt_of_add_lt_add_right (l.trans_lt v1)).trans_le le_self_add

variable (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {z : ℤ} {lo hi u c t : Time}

end
end Gacs.Paper.SteadyBirth
