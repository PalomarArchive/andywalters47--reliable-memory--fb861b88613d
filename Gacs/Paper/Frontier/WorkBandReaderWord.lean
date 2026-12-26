module

public import Gacs.Paper.Frontier.WorkBandMachine
public import Gacs.Paper.Frontier.RecoverReload
public import Gacs.Paper.Uniform.LiveRecoverSmall

/-! §19.1 → §19.5. The three physical source banks are left, home and right in that order. An actual normalized header, including its Rand bit, is exactly the input bit that the work dictionary requests. -/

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


namespace Cycle
open Stage.Pending Loading


open Caller.Field Live.Parity.Height
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)

def sourceRail : Fin 3 → ℕ := ![Slot.retrieved false,Slot.util,Slot.retrieved true]

theorem sourceFit (y : Fin 3) : sourceRail y < 30 := by fin_cases y <;> decide

theorem sourceWord (o : ℤ) (lo hi : Time) (y : Fin 3) :
    Desk.narrow (Desk.raw (message a.frame j.n (bareMachine a j o lo hi)) y.val) =
      Ribbon.normalized (a.headerWidth j.n) (sourceRail y) (rawAt a j o lo hi) := by
  let z := bareMachine a j o lo hi
  fin_cases y
  · exact Post.enlarged (s:=j.s) (k:=Physical.slots j.s) (z.side false)
  · exact Post.enlarged (s:=j.s) (k:=Physical.slots j.s) z.center
  exact Post.enlarged (s:=j.s) (k:=Physical.slots j.s) (z.side true)

theorem sourceBit (o : ℤ) (lo hi : Time) (y : Fin 3) (i : Fin (Recover.panel j.s Access.fixed)) :
    Upper.readBit (Desk.narrow (Desk.raw (message a.frame j.n (bareMachine a j o lo hi)) y.val)) i.val =
      Ribbon.normalized (a.headerWidth j.n) (sourceRail y) (rawAt a j o lo hi) i := by
  rw [sourceWord]
  exact dite_eq_left i.isLt

end Cycle

end
end Gacs.Paper.Frontier.WorkBand
