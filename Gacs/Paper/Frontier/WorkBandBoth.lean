module

public import Gacs.Paper.Frontier.WorkBandCycleGoal

/-! Pinned island obligation for Theorem 3.1. Keep the same installation, the same input and output type and the same success test. Do not require an undamaged strip as a premise of an island theorem. -/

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


def IslandTarget (owner : Installation) : Prop :=
  ∀ g (j : Stage (owner.design g) g.val) (e : j.Task), e.oneIsland →
    ∃ answer, Run owner g e answer

/-- The single all-task statement behind the two branches. This is
a goal. It does not assume that a switch exists to get progress. -/
def AllTasks (owner : Installation) : Prop :=
  ∀ g (j : Stage (owner.design g) g.val), Progress j ∧
    ∀ e : j.Task, ∃ answer, Run owner g e answer

/-- The two branches exhaust the guard of each actual task. -/
theorem split (owner : Installation) :
    AllTasks owner ↔ Target owner ∧ IslandTarget owner := by
  constructor
  · intro all
    exact ⟨fun g j => ⟨(all g j).1,fun e _ => (all g j).2 e⟩,
      fun g j e _ => (all g j).2 e⟩
  rintro ⟨clean,island⟩ g j
  exact ⟨(clean g j).1,fun e => e.covered ((clean g j).2 e) (island g j e)⟩

end Cycle

end
end Gacs.Paper.Frontier.WorkBand
