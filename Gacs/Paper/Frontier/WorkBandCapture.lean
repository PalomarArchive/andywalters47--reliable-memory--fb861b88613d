module

public import Gacs.Paper.Frontier.WorkBandVoters

/-! The capture switch is on throughout one explicit local interval.
That interval has room for two age changes per pitch plus delivery
at the source, even at the boundary. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}


namespace Ballots

def beginAge (s : Level) (r : Fin 3) := Wave.origin s r + 3*Eval.unit s + 2
def endAge (s : Level) (r : Fin 3) := Wave.origin s r + Eval.span s

theorem spanSize (s : Level) (r : Fin 3) (room : 400000000 ≤ s.plan.R) :
    s.compute ≤ beginAge s r ∧ beginAge s r + 2*s.Q+2 < endAge s r ∧
      endAge s r ≤ s.process := by
  have u := (interval s r room).2.2.2
  have k := (stages s).1
  have b : 4*Eval.unit s ≤ Eval.span s := by unfold Eval.unit;omega
  have h : s.compute ≤ Wave.origin s r := Nat.le_add_right _ _
  exact ⟨by unfold beginAge;omega,by unfold beginAge endAge;omega,(Wave.room s r).1⟩

theorem active (s : Level) (r : Fin 3) (room : 400000000 ≤ s.plan.R) (k : ℕ) :
    (Live.clock s k).capture r.val = true ↔ beginAge s r ≤ k ∧ k < endAge s r := by
  rw [Live.Clock.capture,Live.clock,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    beq_iff_eq,decide_eq_true_eq]
  change ((s.compute ≤ k ∧ k < s.process) ∧ (k - s.compute) / Eval.span s = r.val) ∧
    3*Eval.unit s+1 < (k - s.compute) % Eval.span s ↔ _
  have range := spanSize s r room
  unfold beginAge endAge at range ⊢
  have pos : 0 < Eval.span s := by omega
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    have q := Nat.mod_add_div (k-s.compute) (Eval.span s)
    rw [b,Nat.mul_comm (Eval.span s) r.val] at q
    have small := Nat.mod_lt (k-s.compute) pos
    unfold Wave.origin
    omega
  rintro ⟨a,b⟩
  have c : Wave.origin s r ≤ k := by omega
  have q : k-s.compute = k-Wave.origin s r + Eval.span s*r.val := by
    rw [Nat.mul_comm];unfold Wave.origin at c ⊢;omega
  rw [Past.atTick s r k c b,q,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt (by omega)]
  omega

end Ballots
end
end Gacs.Paper.Frontier.WorkBand
