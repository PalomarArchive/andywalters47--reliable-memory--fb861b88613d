module

public import Gacs.Paper.S17.Relight.RepeatEdge

/-! §17.2. §17.2. Convert two-loss control into actual unstruck wings. -/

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



namespace Spread
variable {u w z : Time} {dir : Bool} {n : ℕ}


variable {r : Rims j.s}

theorem standing (q : e.Urgent i v a b) (f : funded j.s)
    (reg : e.Rising r v b) (once : ¬twice e v a) :
    e.planted r a (start j v) := by
  have short : start j v ≤ b+100000*j.s.high := by
    rw [beginAt]
    refine (add_le_add_left q.land.room _).trans ?_
    rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  refine q.held_by_edge f reg short ((begin_before j v).trans (deadline j v)) ?_
  intro k dir m u w z y s h d edge g side t live losses bill support l time call
  exact (once (twoLosses q f g.1 g.2.1 (time.1.le.trans time.2) bill)).elim

/-- No first loss on either exterior is possible on this branch. -/
theorem safe (grown : e.planted r a (start j v)) (side : flank (j:=j) r k) :
    ¬early e v a k := by
  rintro ⟨_,_,t,h,_,gone,_⟩
  exact gone (grown k side t ⟨h.1.le,h.2⟩).1

end Spread
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
