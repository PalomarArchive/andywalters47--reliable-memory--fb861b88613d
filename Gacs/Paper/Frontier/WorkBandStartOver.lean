module

public import Gacs.Paper.Frontier.WorkBandBoundary
public import Gacs.Paper.Gap15.Handover

/-! §20.2. On the pinned program, the five checks, a clean input at the true center and simultaneous receipt in the stronger test imply the exact transition and the physical return or exit. No progress bound is inferred from a completed task. -/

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
   {j : Stage (owner.design goal) goal.val} (e : j.Task) (out : j.Output)

theorem composed (init : j.startBirth) (home : out.input.center = fromRow j.r j.h e.x e.u)
    (clean : Ten.clean j.U.L out.input) (checks : Five owner goal e out)
    (seen : Read owner goal e out) :
    Run owner goal e out := by
  have safe : protectedReads j.r j.h :=
    fun _ _ => Nineteen.transparent j.r j.h j.gridline j.ground.regular
      (j.guarded_handover (owner.room goal) init)
  have cfg := owner.uniformAt goal j.n
  obtain ⟨boot,steps,paid,effect,finish⟩ := checks
  let z := watch owner goal e out
  let work := z.report (owner.blind goal j.n) cfg.1 home clean boot steps paid effect finish
  exact ⟨entering j e safe,home,clean,⟨boot,steps,paid,effect,finish⟩,
    Twenty.executed _ _ cfg.1 cfg.2 clean work.run,seen,departing j e safe finish⟩

end Cycle

end
end Gacs.Paper.Frontier.WorkBand
