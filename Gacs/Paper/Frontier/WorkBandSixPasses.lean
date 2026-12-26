module

public import Gacs.Paper.Frontier.WorkBandPassWord

/-! §19.5. All six physical Legalize passes together preserve the decoded value of every input. The pass targeting a given word re-encodes it. Every other pass preserves its stored symbols. -/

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


open Live.Parity.Height Live.Recover
open scoped Control
variable {installed : Literal (Receiver.plan 305) 128} {g : Goal} {K : ℕ}
    (a : Assembly.Sized g K installed) {δ : ℝ} (j : Stage a.design δ)
    (b : Serving.Deck j o lo hi pivot (Legal.enter j.s))

namespace Legal
variable {d : ℕ} {c : ℕ → ℕ → Time} {h : Fin 6} {u' : Fin 3}

variable (obs : Serving.Bounded j o lo hi c (enter j.s) (Warp.ready (localVisit j.s 0)))
include b obs

theorem allPass (h : Fin 6) {l : ℕ} (one : 1 ≤ l) (three : l ≤ 3) :
    Ribbon.readBand (a.headerWidth j.n) l (Serving.snap j o c (leave j.s h)) =
    Ribbon.readBand (a.headerWidth j.n) l (Serving.snap j o c (cycleAt j.s h)) := by
  by_cases eq : l = bank h
  · rw [eq]; exact passRead a j b obs h
  apply Ribbon.shifted (s:=j.s)
  exact wordHeld a j b obs (by omega) (Nat.le_add_right _ _)
    (dates j.s h b.room).2.1 (Nat.le_add_right _ _) fun _ site lane =>
      sourceFixed a j b h lane site one three (fun bad => (eq bad).elim) le_rfl

theorem throughPasses (y : Fin 3) (n : ℕ) (bound : n ≤ 6) :
    Ribbon.readBand (a.headerWidth j.n) (sourceRail y)
      (Serving.snap j o c (enter j.s + n*(localVisit j.s 0).legalPeriod)) =
    Ribbon.readBand (a.headerWidth j.n) (sourceRail y) (Serving.snap j o c (enter j.s)) := by
  induction n with
  | zero => rw [zero_mul,add_zero]
  | succ n ih =>
    rw [Nat.succ_mul,← add_assoc]
    exact (allPass a j b obs ⟨n,bound⟩
      (by fin_cases y <;> decide : 1 ≤ sourceRail y)
      (by fin_cases y <;> decide)).trans (ih (by omega))

theorem afterLegalize (y : Fin 3) :
    Ribbon.readBand (a.headerWidth j.n) (sourceRail y)
      (Serving.snap j o c (Warp.ready (localVisit j.s 0))) =
    Ribbon.readBand (a.headerWidth j.n) (sourceRail y) (Serving.snap j o c (enter j.s)) := by
  have ready : Warp.ready (localVisit j.s 0) =
      enter j.s + 6*(localVisit j.s 0).legalPeriod :=
    (Nat.add_assoc _ _ _).symm
  rw [ready]
  exact throughPasses a j b obs y 6 le_rfl

end Legal
end Cycle

end
end Gacs.Paper.Frontier.WorkBand

