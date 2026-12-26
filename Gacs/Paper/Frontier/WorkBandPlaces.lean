module

public import Gacs.Paper.Frontier.WorkBandLoad

/-! §19.5. Locate each final argument-copy age before the loader starts. The five input and destination pairs here are projections of the installed copy program. -/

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

namespace Loading
open Systematic
variable {c : Live.Visit} {d k h : ℕ}

def src : Fin 5 → ℕ := ![2,4,131,6,132]
def dst : Fin 5 → ℕ := ![18,16,133,20,134]

theorem place (z : Fin 5) (x : Thread) (k : ℕ) :
    Systematic.stage k x (dst z) =
      if k = z.val then x (src z) else x (dst z) := by
  fin_cases z <;> simp [src,dst,Systematic.stage] <;>
    split_ifs <;> first | rfl | omega

theorem watched (z : Fin 5) : Systematic.needed (dst z) := by
  fin_cases z <;> unfold Systematic.needed Systematic.watch <;> decide

def copyEnd (c : Live.Visit) (r : Fin 3) (z : Fin 5) :=
  Wave.origin c.s r + Eval.unit c.s + pre c r.val + (z.val+1)*c.code

theorem room (paid : calendarFee c.setup ≤ c.s.plan.R) (r : Fin 3) (z : Fin 5) :
    Warp.ready c + 1 ≤ copyEnd c r z ∧
    Wave.origin c.s r + Eval.unit c.s + pre c r.val + 1 ≤ copyEnd c r z ∧
    copyEnd c r z ≤ Wave.base c.s r ∧
    Wave.base c.s r + c.s.Q < Wave.origin c.s r + Eval.span c.s := by
  have costBound : 6*c.legalPeriod+5*c.code+6*c.s.Q ≤ Eval.unit c.s := (c.phase paid).1
  have height : 4*Eval.unit c.s ≤ Eval.span c.s := by unfold Eval.unit;omega
  have pos := (stages c.s).1
  have yes : 0 < (z.val+1)*c.code := Nat.mul_pos (by omega) (costs c).2.1
  have last := Nat.mul_le_mul_right c.code (show z.val+1 ≤ 5 from z.isLt)
  unfold Warp.ready copyEnd Wave.base Wave.origin Desk.begin Systematic.pre
  split
  · omega
  next f =>
    have := Nat.le_mul_of_pos_left (Eval.span c.s) (show 0 < r.val by omega)
    omega

theorem jobAt (c : Live.Visit) (r : Fin 3) (d : ℕ)
    (lo : Wave.origin c.s r ≤ d) (hi : d < Wave.origin c.s r + Eval.span c.s) :
    Systematic.perform c (Live.clock c.s d) =
      Systematic.job c r.val (d-Wave.origin c.s r) := by
  let k := d-Wave.origin c.s r
  have val := Wave.active c.s c.addr r (t := Systematic.day c d)
    (by rw [Systematic.day,Wave.date_count]; exact lo)
    (by rw [Systematic.day,Wave.date_count]; exact hi)
  rw [Wave.offset,Systematic.day,Wave.date_count] at val
  obtain ⟨lu,hu,rem,div⟩ := val
  change (d-c.s.compute)%(c.s.compute/3) = k at rem
  change (d-c.s.compute)/(c.s.compute/3) = r.val at div
  simp only [Systematic.perform,Live.clock,lu,hu,true_and,decide_true,div,rem,r.isLt,Systematic.job]
  rfl

theorem stable (pay : calendarFee c.setup ≤ c.s.plan.R) (r : Fin 3) (z : Fin 5)
    (after : copyEnd c r z ≤ d+1) (last : d < Wave.origin c.s r + Eval.span c.s)
    (x : Thread) :
    Systematic.perform c (Live.clock c.s d) x (dst z) =
      if d+1 = copyEnd c r z then x (src z) else x (dst z) := by
  have c₁ := (room pay r z).2.1
  have c₂ : 6*c.legalPeriod+5*c.code+6*c.s.Q ≤ Eval.unit c.s := (c.phase pay).1
  have c₃ : pre c r.val ≤ 6*c.legalPeriod := by unfold Systematic.pre;split <;> omega
  have limit := Nat.mul_le_mul_right c.code (show z.val+1 ≤ 5 from z.isLt)
  have scale : copyEnd c r z ≤ Wave.origin c.s r + 2*Eval.unit c.s := by unfold copyEnd;omega
  rw [jobAt c r _ (by omega) last,Systematic.job]
  split
  · rw [Systematic.setup,ite_eq_right (by omega),place]
    have kl := (costs c).2.1
    have eq : (d-Wave.origin c.s r-Eval.unit c.s-pre c r.val)/c.code = z.val ↔
        d+1 = copyEnd c r z := by
      rw [Nat.div_eq_iff kl]
      unfold copyEnd at after ⊢
      rw [Nat.succ_mul] at after ⊢
      omega
    simp only [eq]
  rw [ite_eq_right (by omega)]
  rfl

end Loading

end
end Gacs.Paper.Frontier.WorkBand
