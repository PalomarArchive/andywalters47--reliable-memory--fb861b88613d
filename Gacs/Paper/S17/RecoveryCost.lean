module

public import Gacs.Paper.S17.RecoveryWindow
public import Gacs.Paper.Gap15.ClockOriginFinal

/-! §17.2 → §20.2. The existing large time reserve for an unresolved wait pays both the six test dwells and the longer attribution lookback before its final accepted capture. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Gap15
variable {p : Design} {δ : ℝ} {j : Stage p δ} {x : ℤ} {i m k : ℕ} {a b t v u w : Time}

namespace Pending

theorem within_bridge (s : Level) :
    6*s.high + attribSpan s + Nineteen.lookback s ≤ (bridgeLimit s:Time)*s.high := by
  have scale : attribUnits+2+6 ≤ 10000000000000 := by decide
  have n : 6 + attribUnits*s.Q + 2*s.Q ≤ bridgeLimit s := by
    have h := Nat.mul_le_mul_right s.Q scale
    rw [add_mul,add_mul] at h
    have sz := (stages s).1
    unfold bridgeLimit
    omega
  calc
    _ = (((6 + attribUnits*s.Q + 2*s.Q:ℕ):Time))*s.high := by
      unfold Nineteen.lookback attribSpan destruction attribUnits tau Level.high
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr n) zero_le

variable {e : j.Pending}

theorem Record.earlierGuard (d : e.Record e.v w v)
    (room : Lift21.wideEnough ≤ j.s.plan.R) (debt : e.unresolved)
    (t : Time) (early : w < t+(6*j.s.high+attribSpan j.s)) :
    e.a < t+2*j.s.next.high := by
  have long := (add_le_add_right (within_bridge j.s) e.u).trans_lt (e.far room debt)
  have tail : v ≤ w+2*j.s.next.high := d.word.1.2.2.1
  have recent : e.v < v+Nineteen.lookback j.s := d.last.2.1
  rw [←add_assoc] at long
  have first := lt_of_add_lt_add_right (long.trans recent)
  have hi := first.trans (tail.trans_lt (add_lt_add_left early _))
  rw [add_right_comm t] at hi
  exact (le_self_add.trans e.watched.2.2.1).trans_lt (lt_of_add_lt_add_right hi)

end Pending

end Stage

end
end Gacs.Paper.Frontier
