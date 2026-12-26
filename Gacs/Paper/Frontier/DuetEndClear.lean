module

public import Gacs.Paper.Frontier.DuetEndSurvey

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

variable {y : ℤ} {l : Fin 3}

namespace FirstInk
variable {x X : ℤ} {p q : Time} {n : ℕ}

open Ridge Ridge.Barrier
variable {O : ℤ} {D : Bool}

/-- Simultaneous return follows from the two measured absence
bounds, even when the two damaged histories differ. -/
theorem endsReturn : EndsReturn := by
  intro g j o x t b dry row owner late u early room
  have width := reach_modulus j.s
  have left : sector j.s o (pitch j o 0) true := by
    refine ⟨(0:ℕ),rfl,?_,?_⟩
    · unfold innerAddr;omega
    simp only [ite_true,Twelve.center]
    omega
  have right : sector j.s o (pitch j o (j.s.Q-1)) false := by
    refine ⟨↑(j.s.Q-1),rfl,?_,?_⟩
    · unfold innerAddr;omega
    simp only [Bool.false_eq_true,ite_false,Twelve.center]
    omega
  have lf : 0 < j.s.Q := by omega
  have rt : j.s.Q-1 < j.s.Q := by omega
  exact Gacs.Paper.Frontier.crowded (j.slice_bound (Sprout.funds j))
    (endSurvey dry row owner late early lf left) (endSurvey dry row owner late early rt right)
    (Sprout.stamped row lf) (Sprout.stamped row rt) le_rfl room

theorem endClear : EndClear := by
  intro bridge g j o x a w t b u d D start born cap dry owner floor warm date quote
    vote during origin home age arm long
  have row := (cap.2.1 t le_rfl le_self_add).1.cohort
  have before : w ≤ b := le_self_add.trans date.le
  have late : 4*j.s.high < b :=
    (le_add_self.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (by norm_num : (4:Time) ≤ 267) zero_le) a)).trans_lt
      (warm.trans_le before)
  have tips := endsReturn (dryPrefix born dry) row owner late
  obtain ⟨v,vb,vt,soon,edge⟩ := bridge start born cap dry owner floor warm date quote vote
    during origin home age arm long tips
  obtain ⟨q,l,r,ev⟩ := settleWindow born dry vb vt floor warm before vote soon edge
  exact ⟨q,l,r.trans vt,r.trans_lt soon,ev⟩

#print axioms endsReturn
#print axioms endClear

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

