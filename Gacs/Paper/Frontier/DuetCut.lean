module

public import Gacs.Paper.Frontier.DuetCutGoal

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

/-- The last visit to each source commits the canonical word.
Later visits to a different source preserve every symbol of it. -/
theorem corrected : CutWordGoal := by
  intro g j o a b c pivot deck dates' y
  let A := Ribbon.receiver305 g
  let w := localVisit j.s 0
  let rail := sourceRail y
  let initial := Ribbon.readBand (A.headerWidth j.n) rail
    (Serving.snap j o c (enter j.s))
  have one : 1 ≤ rail := by unfold rail; fin_cases y <;> decide
  have three : rail ≤ 3 := by unfold rail; fin_cases y <;> decide
  have upto (n : ℕ) (cap : n ≤ 6) (done : ∃ h : Fin 6, h.val < n ∧ rail = bank h) :
      Ribbon.wordAt (checks j.s) (degree j.s A.degree) rail
        (Serving.snap j o c (enter j.s + n*w.legalPeriod)) =
        Ribbon.canonical A.scale initial := by
    induction n with
    | zero => exact False.elim (Nat.not_lt_zero _ done.choose_spec.1)
    | succ n ih =>
      let h : Fin 6 := ⟨n,cap⟩
      rw [Nat.succ_mul n w.legalPeriod,← add_assoc (enter j.s)]
      by_cases matchRail : rail = bank h
      · rw [matchRail]
        refine (passWord A j deck dates' h).trans ?_
        rw [← matchRail]
        exact congrArg (Ribbon.canonical A.scale)
          (throughPasses A j deck dates' y n (by omega))
      have unchanged := wordHeld A j deck dates' (show rail < 30 from by omega)
        (show enter j.s ≤ cycleAt j.s h from Nat.le_add_right _ _)
        (show leave j.s h ≤ Warp.ready w from (Legal.dates j.s h deck.room).2.1)
        (Nat.le_add_right _ _) fun _ site lane =>
          sourceFixed A j deck h lane site one three (fun same => (matchRail same).elim) le_rfl
      refine unchanged.trans (ih (by omega) ?_)
      obtain ⟨u,lt,hit⟩ := done
      refine ⟨u,?_,hit⟩
      by_contra! ge
      have eq : u = h := Fin.ext (show u.val = n by omega)
      exact matchRail (eq ▸ hit)
  have all : ∃ h : Fin 6, h.val < 6 ∧ rail = bank h := by
    unfold rail
    fin_cases y
    · exact ⟨1,by decide,rfl⟩
    · exact ⟨5,by decide,rfl⟩
    · exact ⟨3,by decide,rfl⟩
  change Ribbon.wordAt _ _ rail (Serving.snap j o c (Warp.ready w)) = Ribbon.canonical A.scale initial
  rw [show Warp.ready w = enter j.s + 6*w.legalPeriod from (Nat.add_assoc _ _ _).symm]
  exact upto 6 le_rfl all

#print axioms corrected

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

