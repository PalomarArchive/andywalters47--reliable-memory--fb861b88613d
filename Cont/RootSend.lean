module

public import Cont.RootTime
public import Cont.Service

/-! **The root of the arm on the stage.** On a stretch of a row whose members carry the growth flag to k above the Process
age, the end member toward k is a growth sender (`Ready`) on a closed interval of m-1 dwells, for each m with
2m+6 ≤ expandAges·Q, and each word it can write there has the growth wish. With `Service.sender`: from bids toward a guarded
base over two upper periods. The interval lies in the work period which COMPUTES the visible bid, before its last switch. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Control Gap15
open Gacs.Paper.Frontier Gacs.Paper.Frontier.WorkBand
open Stage Stage.Ballot Stage.Pending
open scoped Classical ENNReal
noncomputable section

/-- The end pitch of a row toward k, and the pitch beside it inside the row. -/
def endIx (s : Level) (k : Bool) : ℕ := if k then s.Q-1 else 0
def innerIx (s : Level) (k : Bool) : ℕ := if k then s.Q-2 else 1

section
variable {D : Design} {δ : ℝ} {j : Stage D δ} {o : ℤ} {lo hi : Time} {pivot : ℕ}

theorem end_on (s : Level) (k : Bool) : endIx s k < s.Q ∧ innerIx s k < s.Q ∧ (endIx s k:ℤ) = endAddr s k := by
  have q := (stages s).1
  cases k <;> simp only [endIx,innerIx,endAddr,Bool.false_eq_true,ite_false,ite_true] <;> refine ⟨by omega,by omega,?_⟩
  · simp
  · omega

theorem end_near (j : Stage D δ) (o : ℤ) (k : Bool) :
    Gap15.near j.A (Nineteen.place j.s o (endIx j.s k)) (!k) = Nineteen.place j.s o (innerIx j.s k) := by
  have q := (stages j.s).1
  cases k
  · exact (j.pitch_next o 0).1
  · have e : endIx j.s true = innerIx j.s true+1 := by simp only [endIx,innerIx,ite_true]; omega
    rw [e]
    exact (j.pitch_next o _).2

theorem pace_small {c : ℕ} (small : c ≤ 100000) : 3*growDelay+1440+c ≤ 1400000000 := by
  have e : 3*growDelay+1440+100000 ≤ 1400000000 := by
    norm_num [Gap15.growDelay,Gap15.armCost,Twelve.healSpan,Gap15.outCost,Gap15.returnCost,Gap15.markDelay,Twelve.p₂,Twelve.p₀,Twelve.delta]
  exact (Nat.add_le_add_left small _).trans e

end

variable (goal : Goal) {j : Stage (Assembly.receiver.design goal) goal.val} {x : ℤ} {a : Time}

end
end Gacs.Paper.SteadyBirth
