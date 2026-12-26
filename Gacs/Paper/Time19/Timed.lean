module

public import Gacs.Paper.Time19.Countdown

/-! The finite decoder lag fits strictly between the trigger and
the next lower switch, even for asymmetric dwells. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Pending WorkBand
open scoped Classical Control
noncomputable section

theorem lagFits (f : Layout) (n : ℕ) :
    (delay f n:Time) < (Eleven.lower f.R n:Time) := by
  cases n with
  | zero =>
    rw [delay,Nat.cast_zero]
    exact (limits ⟨f,0⟩).2.2.1
  | succ n =>
    have big : 23*(Eleven.upper f.R n:ℝ) ≤ Eleven.upper f.R (n+1) := (Eleven.step f.large n).bigH
    have ratio := (limits ⟨f,n+1⟩).2.2.2.2
    change 2*(Eleven.upper f.R (n+1):Time) ≤ 3*Eleven.lower f.R (n+1) at ratio
    have pos : (0:ℝ) < Eleven.upper f.R n := by exact_mod_cast (scales_pos f.large n).2.2
    rw [←NNReal.coe_le_coe] at ratio
    rw [←NNReal.coe_lt_coe,delay]
    push_cast at ratio ⊢
    linarith

end
end Gacs.Paper.Frontier.Time19
