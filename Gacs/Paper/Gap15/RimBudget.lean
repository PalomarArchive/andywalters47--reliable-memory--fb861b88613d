module

public import Gacs.Paper.Gap15.RimElapsed
public import Gacs.Paper.S11.Charged

/-! §§16–20. Before a second Compute could begin, the last reset would have had to occur within the decoder's anchor horizon. Use the deployed dwell ratio, without asking that an external arm advance. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}

namespace WindowCost

def allowance (s : Level) := s.compute/4

theorem sizes (s : Level) (room : 400000000 ≤ s.plan.R) :
    400000000*s.Q ≤ s.compute ∧
    hiFactor s.plan.R s.n ≤ 600*s.compute ∧
    2*allowance s+10+2*s.Q < s.compute := by
  have p : 0 < s.next.P := (lengths s.plan (s.n+1)).2.2.1
  have q := (stages s).1
  have low := Nat.mul_le_mul_right s.Q (Nat.le_mul_of_pos_right s.plan.R p)
  have k := Nat.mul_le_mul_right s.Q (Nat.mul_le_mul_right s.next.P
    (Nat.le_mul_of_pos_left s.plan.R s.plan.positive))
  have charge := (period_factors s.plan.large s.n).2
  rw [Twelve.elapsed] at charge
  have small := Nat.mul_le_mul_right s.Q room
  change hiFactor s.plan.R s.n = 132*s.U+s.plan.R*s.Q at charge
  unfold allowance
  unfold Level.U Level.stop Level.growing Level.process Level.compute at *
  omega

/-- Two factors of R already dwarf the settling wait. -/
theorem wide_row (s : Level) (room : 400000000 ≤ s.plan.R) : 160000000000000000 ≤ s.Q :=
  (Nat.pow_le_pow_left room 2).trans
    (Nat.pow_le_pow_right (show 1 ≤ s.plan.R by omega) (show 2 ≤ s.n+2 by omega))

theorem fits (s : Level) (room : 400000000 ≤ s.plan.R) :
    s.next.high+900000000005*s.high ≤ s.next.low+(allowance s:Time)*s.high := by
  obtain ⟨cost,limit,slack⟩ := sizes s room
  have q := wide_row s room
  have rate : 71*hiFactor s.plan.R s.n + 900000000005000000 ≤ 1000000*allowance s := by
    unfold allowance
    omega
  have budget := Nat.mul_le_mul_right (Eleven.upper s.plan.R s.n) rate
  rw [Nat.add_mul,mul_assoc,mul_assoc,mul_comm (hiFactor _ _) _] at budget
  change 71*Eleven.upper s.plan.R (s.n+1)+900000000005000000*Eleven.upper s.plan.R s.n ≤
      1000000*(allowance s*Eleven.upper s.plan.R s.n) at budget
  have close := s.plan.tight (s.n+1)
  have bound : Eleven.upper s.plan.R (s.n+1) + 900000000005*upper s.plan.R s.n ≤
      Eleven.lower s.plan.R (s.n+1) + allowance s*upper s.plan.R s.n := by omega
  unfold Level.high Level.low Level.next
  exact_mod_cast bound

end WindowCost

end Stage

end
end Gacs.Paper.Frontier

