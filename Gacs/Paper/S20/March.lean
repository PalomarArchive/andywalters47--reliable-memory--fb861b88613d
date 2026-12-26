module

public import Gacs.Paper.S20.Low

/-! Consumer F through 20.2(4). A failed
sibling test is a pending action. The
counter stays due without an age write
or an early second opportunity. This
distinguishes the timing used here from
a fresh p₁ delay on every failed test. -/

@[expose] public section

namespace Gacs.Paper.Twenty

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen
open scoped Classical ENNReal
noncomputable section

open Fifteen

variable {s : Level} (u : Ten.Input (Cell s)) (w : Counter p₁)

def pendingMarch : Cell s × Counter p₁ :=
  ((march u w).1,if w.val = 1 ∧ ¬mayMarch u then w else (march u w).2)

/-- The pending convention leaves every
individual age write unchanged. In
particular a blocked step consumes no
extra advance on the lower timing trace. -/
theorem pending_cost :
    excess u.center.age (pendingMarch u w).1.age w (pendingMarch u w).2 = 0 := by
  by_cases k : w.val = 1 ∧ ¬mayMarch u
  · have e := mt (moves u w).mp (fun a => k.2 a.2)
    rw [not_not] at e
    unfold pendingMarch
    rw [ite_eq_left k,e]
    change excess u.center.age u.center.age w w = 0
    rw [excess,(Fourteen.offset_zero _ _).mpr rfl]
    omega
  simp only [pendingMarch,ite_eq_right k]
  exact march_no_excess u w

/-- Once the guard passes the very
next update of a due cell increments
the age and reloads the full counter. -/
theorem pending_write (j : Ten.Input (Cell s)) (h : w.val = 1)
    (b : ¬mayMarch u) (k : mayMarch j) :
    (pendingMarch j (pendingMarch u w).2).1.age.val = j.center.age.val+1 ∧
    (pendingMarch j (pendingMarch u w).2).2 = loaded p₁ := by
  simp only [pendingMarch,h,b,not_false_eq_true,and_self,ite_true,k,not_true_eq_false,
    and_false,ite_false]
  unfold march
  rw [ite_eq_left ⟨(fires _).mpr h,k⟩]
  exact ⟨(plus_age k.2.1).1,by simp [waitStep,h]⟩

end
end Gacs.Paper.Twenty
