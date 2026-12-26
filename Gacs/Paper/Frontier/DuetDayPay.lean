module

public import Gacs.Paper.Time19.PressureRipeRangeGerm
public import Gacs.Paper.Time19.PressureInbound
public import Gacs.Paper.Time19.PressureRipeRangePrice
public import Gacs.Paper.Frontier.DuetGermClock

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
open Control
open Ten (Input)
set_option maxRecDepth 8000
set_option maxHeartbeats 750000
noncomputable section

open Time19.Chase Time19.Chase.Pressure Time19.Chase.Pressure.Ripe
open Seventeen.Locus Gap15 Cradle Cradle.Glass Ribbon
variable {g : Goal} {j : MachineStage g} {o c x : ℤ} {v t q r : Time}


/-- The first upper switch fits the startup bill for even the latest
internal germ. The allowance includes the 1033 Q lookback from ownership. -/
theorem dayUpper (s : Level) : s.next.high ≤ (dayCalls s:Time)*s.high := by
  have eq : hiFactor s.plan.R s.n = p₁*s.U + s.plan.R*s.Q := by
    rw [←Twelve.elapsed,hiFactor,Eleven.U,Level.Q]
    ring
  have large : s.plan.R*s.Q ≤ Pressure.scale s :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Eleven.lengths s.plan (s.n+1)).2.2.1)
  have bound : hiFactor s.plan.R s.n ≤ dayCalls s := by
    rw [eq,dayCalls,show p₁=132 by rfl]
    omega
  change (Eleven.upper s.plan.R (s.n+1):Time) ≤ _
  rw [Eleven.upper,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr bound) zero_le |>.trans_eq (mul_comm _ _)

theorem dayPay (s : Level) (room : 1024 ≤ s.plan.K) (rich : 400000000 ≤ s.plan.R)
    {m : ℕ} (older : s.U-1 ≤ m+768*s.Q) :
    s.next.high + 1033*(s.Q:Time)*s.high <
      (↑(p₁*m):Time)*s.low + (s.compute:Time)*s.low := by
  have grant := (priceNumbers s room rich).2.1
  have q := (stages s).1
  have p : 0 < s.next.P := (Eleven.lengths s.plan (s.n+1)).2.2.1
  have floor : 400000000*s.Q ≤ s.compute :=
    Nat.mul_le_mul_right _ (rich.trans ((Nat.le_mul_of_pos_left _ (by omega : 0 < s.plan.K)).trans
      (Nat.le_mul_of_pos_right _ p)))
  have budget : (dayCalls s+1033*s.Q)*1000071 ≤
      (p₁*m+s.compute-1)*1000000 := by
    rw [show p₁ = 132 by rfl] at grant ⊢
    have pos : 0 < s.compute := by omega
    rw [Nat.add_sub_assoc pos]
    have gap : 399999999*s.Q ≤ s.compute-1 := by omega
    exact (show ∀ u k d Q m : ℕ, 4*d*1000071 ≤ (4*(132*u)+k)*1000000 →
      u ≤ m+768*Q → 399999999*Q ≤ k →
      (d+1033*Q)*1000071 ≤ (132*m+k)*1000000 by
        intro u k dd l z ma mb mc
        linarith only [ma,mb,mc,Nat.zero_le l])
      (s.U-1) (s.compute-1) _ _ _ grant older gap
  have first := (add_le_add_left (dayUpper s) (1033*(s.Q:Time)*s.high))
  have past := shiftPrice s budget
  rw [Nat.cast_add,Nat.cast_mul 1033,Nat.cast_ofNat,add_mul] at past
  apply lt_of_le_of_lt (first.trans past)
  rw [←add_mul,←Nat.cast_add]
  apply mul_lt_mul_of_pos_right _ (limits s).2.2.1
  exact Nat.cast_lt.mpr (by omega)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk

