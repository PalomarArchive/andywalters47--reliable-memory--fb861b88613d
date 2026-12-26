module

public import Gacs.Paper.Gap15.ClockOriginRepeat

/-! G · §19.5 → §20.2. Even the oldest eligible capture at the end of a disputed wait lies inside the paid guard, including both warm dwells and the lower tests they use. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m : ℕ} {i j : Event}


namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)


variable {w : Time}


def leadIn (s : Level) (t : Time) := t-3*s.high

theorem ample (s : Level) : 3*s.high + Nineteen.lookback s ≤
    (bridgeLimit s:Time)*s.high := by
  have eq : (Nineteen.lookback s:Time) = (2*s.Q:Time)*s.high := by
    unfold Nineteen.lookback Level.high;push_cast;rfl
  rw [eq,←add_mul]
  apply mul_le_mul_of_nonneg_right _ zero_le
  have := (stages s).1
  exact_mod_cast (show 3+2*s.Q ≤ bridgeLimit s by unfold bridgeLimit;omega)

theorem far (room : Lift21.wideEnough ≤ j.s.plan.R) (debt : e.unresolved) :
    e.u + (bridgeLimit j.s:Time)*j.s.high < e.v :=
  (paid_area (a:=e.u) (u:=e.u) j.s room (le_self_add.trans le_self_add)).2.trans_lt debt.1.1

def roomAt (w : Time) := w+62000000*j.s.high ≤ e.u+(bridgeLimit j.s:Time)*j.s.high

namespace Record
variable {e} (d : e.Record t w v)
include d

theorem guard_at (long : e.u+3*j.s.high+Nineteen.lookback j.s ≤ t) :
    j.protectedBand e.y e.a (leadIn j.s w) e.v := by
  have front : e.a+3*j.s.high ≤ e.u := e.watched.2.2.1
  have tail : v ≤ w+2*j.s.next.high := d.word.1.2.2.1
  have recent : t < v+Nineteen.lookback j.s := d.last.2.1
  have start : e.u+3*j.s.high < v := by
    apply lt_of_add_lt_add_right (a:= (Nineteen.lookback j.s:Time))
    exact long.trans_lt recent
  have paid : e.u < leadIn j.s w+2*j.s.next.high := by
    have t : w ≤ leadIn j.s w + 3*j.s.high := le_tsub_add
    apply lt_of_add_lt_add_right (a:=3*j.s.high)
    rw [add_right_comm (leadIn j.s w)]
    exact start.trans_le (tail.trans (add_le_add_left t _))
  exact j.arm_watch e.watched.1 e.watched.2.1 (front.trans_lt paid) e.watched.2.2.2.1

end Record

theorem Record.guard {e : j.Pending} (d : e.Record e.v w v)
    (room : Lift21.wideEnough ≤ j.s.plan.R) (debt : e.unresolved) :
    j.protectedBand e.y e.a (leadIn j.s w) e.v := by
  apply d.guard_at
  rw [add_assoc]
  exact (add_le_add_right (ample j.s) _).trans (e.far room debt).le

end Stage.Pending

end
end Gacs.Paper.Frontier
