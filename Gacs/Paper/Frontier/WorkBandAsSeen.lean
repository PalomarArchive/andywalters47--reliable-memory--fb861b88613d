module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.WorkBandCycleGoal

/-! §20.2. Equivalent hidden sides can be normalized without changing the physical read times, instruction, value or terminal decision. The exact upper neighborhood at a common time remains a separate obligation. -/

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

variable (owner : Installation) (goal : Goal)
    {j : Stage (owner.design goal) goal.val} (e : j.Task)

theorem asSeen (out : j.Output) {y : Ten.Input j.U.S}
    (same : j.sees out.input = j.sees y)
    (h : Five owner goal e out) :
    Five owner goal e {out with input := y} := by
  let z := watch owner goal e out
  obtain ⟨boot,steps,time,op,finish⟩ := h
  exact ⟨z.sameHeard same boot,steps,time,z.sameAction same op,finish⟩

end Cycle

end
end Gacs.Paper.Frontier.WorkBand
