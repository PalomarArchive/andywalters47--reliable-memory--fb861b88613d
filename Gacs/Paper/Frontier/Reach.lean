module

public import Gacs.Paper.Frontier.ReachPaid

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal Control
noncomputable section

namespace Reach
open Stage
variable {p : Design} {d : ℝ} {j : Stage p d} {x y z : ℤ} {b t : Time}

/-- Gács 21.5. The contact can be arbitrarily old. Its first
occupation is early enough for the adjacent request. Preserve a
resulting contact to the final observation using 21.4. -/
theorem one : ReachGoal := by
  intro p d r j init quick supply y x t dist gap _ deadline touch
  have paidTime : Lift21.stint p.base.plan r.n = 29*j.M.P.upper := by
    change ((26:Time)+3)*j.M.P.upper = _
    norm_num
  rw [paidTime] at deadline ⊢
  have safe := paid r dist deadline
  apply prolong (j:=j) supply safe
  obtain ⟨z,a,close,seen⟩ := touch
  have on : j.present z t := (j.display.mp seen).1
  obtain ⟨b,bt,sw,present,zero|born⟩ := Time19.Chase.firstAt (j:=j) on
  · subst b
    exact ((p.present j.n _).mp present (opens r.m r.w r.localInput.init r.n z)).elim
  apply ahead init quick safe sw born
  · change |z-y| < (j.M.B:ℤ) at close
    change |x-y| ≤ (j.M.B:ℤ) at gap
    rw [abs_lt] at close ⊢
    rw [abs_le] at gap
    omega
  rw [←NNReal.coe_le_coe] at bt ⊢
  push_cast
  linarith [NNReal.coe_nonneg j.M.P.upper]

end Reach

end
end Gacs.Paper.Frontier
