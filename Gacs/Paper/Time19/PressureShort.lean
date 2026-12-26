module

public import Gacs.Paper.Time19.PressureCalendar

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section


namespace Pressure
open Control
open Ten (Input)

def scale (s : Level) := s.plan.R * s.next.P * s.Q

theorem reserve (s : Level) : 4529 ≤ scale s := by
  have base : 23 ≤ s.plan.R := s.plan.large
  have q := (stages s).1
  have a : 0 < s.next.P := (Eleven.lengths s.plan (s.n+1)).2.2.1
  have h : 23 * 1 * 210 ≤ scale s :=
    Nat.mul_le_mul (Nat.mul_le_mul base a) q
  exact le_trans (by decide) h

theorem underBudget (s : Level) :
    bill s.plan s.n (rounds s.plan s.n) ≤ 2*(scale s:Time)*s.high := by
  have start : SelfOrg.start s.plan s.n + Eleven.upper s.plan.R s.n ≤
      scale s * Eleven.upper s.plan.R s.n := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ (reserve s))
    have h := (rise_bounds s.plan s.n).2
    norm_num [SelfOrg.start,C₂,Twelve.span₀]
    omega
  have next : rounds s.plan s.n * duration s.plan s.n ≤ scale s * Eleven.upper s.plan.R s.n := by
    have h : rounds s.plan s.n * Lift21.ticks ≤ s.next.P := Nat.div_mul_le_self (s.plan.a^(s.n+2)) Lift21.ticks
    calc
      _ = s.plan.R * (rounds s.plan s.n * Lift21.ticks) * s.Q * Eleven.upper s.plan.R s.n := by
          unfold Lift21.duration Level.Q
          ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h))
  unfold bill Level.high
  rw [two_mul,add_mul]
  exact_mod_cast Nat.add_le_add start next

theorem cheapScale (s : Level) (room : 1024 ≤ s.plan.K) :
    4 * (2*(scale s:Time)*s.high) < (s.compute:Time)*s.low := by
  have small : 12 * scale s < s.compute := by
    have pos : 0 < scale s := lt_of_lt_of_le (by decide) (reserve s)
    rw [Level.compute,mul_assoc s.plan.K,mul_assoc s.plan.K]
    exact Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (by decide) room) pos
  calc
    _ = 4*(scale s:Time)*(2*s.high) := by ring
    _ ≤ 4*(scale s:Time)*(3*s.low) :=
        mul_le_mul_of_nonneg_left (limits s).2.2.2.2 zero_le
    _ = (↑(12*scale s:ℕ):Time)*s.low := by push_cast;ring
    _ < _ := mul_lt_mul_of_pos_right (Nat.cast_lt.mpr small) (limits s).2.2.1

theorem cheap (s : Level) (room : 1024 ≤ s.plan.K) :
    4 * bill s.plan s.n (rounds s.plan s.n) < (s.compute:Time)*s.low :=
  (mul_le_mul_of_nonneg_left (underBudget s) zero_le).trans_lt (cheapScale s room)

theorem earlyStop : EarlyStop := fun _ e _ room =>
  (mul_le_mul_of_nonneg_left e.early zero_le).trans_lt (cheapScale e.j.s room)
end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
