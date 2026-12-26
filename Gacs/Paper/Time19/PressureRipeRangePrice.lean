module

public import Gacs.Paper.Time19.PressureRipeRangeGoal

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase.Pressure.Ripe
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
open Control
open Ten (Input)
set_option maxRecDepth 4096
set_option maxHeartbeats 750000
noncomputable section

variable {g : Goal} {e : Round g} {o c y : ℤ} {u t a b v : Time} {i k : ℕ} {d : Bool}
variable {s : Level}

def dayCalls (s : Level) := 2*scale s+(132*s.U+10000*s.Q)

theorem priceNumbers (s : Level) (room : 1024 ≤ s.plan.K) (rich : 400000000 ≤ s.plan.R) :
    dayCalls s+900000000001 ≤ 2*hiFactor s.plan.R s.n ∧
    4*dayCalls s*1000071 ≤ (4*(p₁*(s.U-1))+(s.compute-1))*1000000 ∧
    4*(p₁*(s.U-1)) ≤ 1700*(s.compute-1) := by
  have q := (stages s).1
  have big : 400000000*s.Q ≤ scale s := by
    have p : 1 ≤ s.next.P := (Eleven.lengths s.plan (s.n+1)).2.2.1
    exact Nat.mul_le_mul_right _ (rich.trans (Nat.le_mul_of_pos_right _ p))
  have u : s.U = 2*s.compute + scale s + 13*s.Q := by
    unfold Level.U Level.stop Level.growing Level.process Level.compute scale
    ring
  have k : 1024*scale s ≤ s.compute := by
    rw [Level.compute,mul_assoc s.plan.K,mul_assoc s.plan.K]
    exact Nat.mul_le_mul_right _ room
  have high : 132*s.U ≤ hiFactor s.plan.R s.n :=
    (Twelve.elapsed s).symm.le.trans (large_factors s.plan.large s.n).2.2.1
  unfold dayCalls
  rw [show p₁ = 132 by rfl]
  omega

theorem shiftPrice (s : Level) {m n : ℕ} (cost : m*1000071 ≤ n*1000000) :
    (m:Time)*s.high ≤ (n:Time)*s.low := by
  have small : m * Eleven.upper s.plan.R s.n ≤ n * Eleven.lower s.plan.R s.n := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 1000000 by decide)
    calc
      _ = m * (1000000 * Eleven.upper s.plan.R s.n) := by ring
      _ ≤ m * (1000071 * Eleven.lower s.plan.R s.n) := Nat.mul_le_mul_left _ (s.plan.tight s.n)
      _ = m*1000071 * Eleven.lower s.plan.R s.n := by ring
      _ ≤ n*1000000 * Eleven.lower s.plan.R s.n := Nat.mul_le_mul_right _ cost
      _ = _ := by ring
  unfold Level.high Level.low
  exact_mod_cast small

theorem wideBudget : WideBudget := by
  intro _ g e
  obtain ⟨enough,margin,surplus⟩ := priceNumbers e.j.s (room1024 e) (huge g)
  have cap : horizon e ≤ (dayCalls e.j.s:Time)*e.j.s.high := by
    have early := e.early
    unfold horizon dayCalls
    rw [Nat.cast_add (2*scale e.j.s),add_mul,Nat.cast_mul 2,Nat.cast_ofNat]
    exact add_le_add_left early _
  refine ⟨?_,?_,?_⟩
  · have small : dayCalls e.j.s * Eleven.upper e.j.s.plan.R e.j.s.n +
        900000000001*Eleven.upper e.j.s.plan.R e.j.s.n ≤ 2*Eleven.upper e.j.s.plan.R (e.j.s.n+1) := by
      rw [←add_mul,Eleven.upper,mul_left_comm,mul_comm (Eleven.upper _ _)]
      exact Nat.mul_le_mul_right _ enough
    refine (add_le_add_left cap _).trans (le_trans ?_ le_add_self)
    change _ ≤ 2*(Eleven.upper e.j.s.plan.R (e.j.s.n+1):Time)
    unfold Level.high
    exact_mod_cast small
  · refine (mul_le_mul_of_nonneg_left cap zero_le).trans ?_
    have grant := shiftPrice e.j.s margin
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_mul] at grant
    unfold launchCost slice
    simpa only [mul_assoc,Nat.cast_ofNat] using grant
  · apply min_eq_right
    have grant := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=Time) |>.mpr surplus)
      (zero_le : (0:Time) ≤ e.j.s.low)
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul 1700,Nat.cast_ofNat] at grant
    unfold launchCost slice
    simpa only [mul_assoc,Nat.cast_ofNat] using grant

end
end Gacs.Paper.Frontier.Time19.Chase.Pressure.Ripe
