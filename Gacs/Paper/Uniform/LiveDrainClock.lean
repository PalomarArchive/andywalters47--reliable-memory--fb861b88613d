module

public import Gacs.Paper.Uniform.LivePeriod23

/-! §§18.3, 19.12. The dates of the periods of one tiled run. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave
open Twelve Seventeen Template Access Mail
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n : ℕ}

theorem priceMail (s : Level) :
    210 ≤ s.Q ∧ s.Q ≤ margin s ∧ 23*margin s ≤ s.compute ∧ s.process = 2*s.compute := by
  have pos : 0 < s.next.P := (Eleven.lengths s.plan (s.n+1)).2.2.1
  have a := s.plan.positive
  refine ⟨(stages s).1,Nat.le_mul_of_pos_left _ a,?_,by unfold Level.process Level.compute;omega⟩
  have t := s.plan.large.trans (Nat.le_mul_of_pos_right s.plan.R pos)
  have h := Nat.mul_le_mul_right (s.plan.K*s.Q) t
  unfold Level.compute margin
  convert h using 1
  ring

namespace Drainage

def Aligned (v : Literal p m) (d : Seed s) (t : ℕ) :=
  Turn.rowAt d.paint (Turn.Powered.controls (d.line v t)) t

def zeroAt (s : Level) (n : ℕ) := 132*(s.U*n)
def startAt (s : Level) (n : ℕ) := zeroAt s n + if n=0 then 0 else 65*s.Q

theorem zero (s : Level) : startAt s 0 = 0 := by simp [startAt,zeroAt]

theorem offsetStep (s : Level) (n : ℕ) :
    zeroAt s (n+1) = zeroAt s n + 132*s.U := by
  rw [zeroAt,zeroAt,Nat.mul_succ,Nat.mul_add]

end Drainage

end
end Gacs.Paper.Uniform.Live.Desk.Wave
