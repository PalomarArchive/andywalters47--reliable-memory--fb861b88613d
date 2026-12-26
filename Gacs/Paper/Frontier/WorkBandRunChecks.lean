module

public import Gacs.Paper.Frontier.WorkBandBoth
public import Gacs.Paper.Frontier.WorkBandMailCut

/-! The output record used in Cycle.Run suffices for both the direct legality and the wide atomicity tests of §10.16. The latter still requires a physical simultaneous read. The same tape, program and execution supply both conclusions. -/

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


variable (owner : Installation) (g : Goal) {j : Stage (owner.design g) g.val}
    (e : j.Task) (out : j.Output) (run : Run owner g e out)

include run

def Run.work : Twenty.Work (owner.design g).program (owner.frame g j.n)
    j.r j.h e.x e.a e.u e.v :=
  let w := run.2.2.2.1
  (watch owner g e out).report (owner.blind g j.n) (owner.uniformAt g j.n).1
    run.2.1 run.2.2.1 w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2

theorem Run.observed (wide : Twenty.guarded j.r j.h e.x e.a true) :
    ∀ cfg law, Twenty.commonRead j.r j.h e.x e.a e.v e.u
      (Twenty.evaluation (owner.design g).program (owner.frame g j.n) j.r j.h cfg law e.before
        (Run.work owner g e out run)) :=
  fun _ _ => by
    obtain ⟨t,early,late,same⟩ := run.2.2.2.2.2.1 wide
    exact ⟨t,early,late,Eq.mp (congrArg (Ten.clean j.U.L) same) run.2.2.1,congrArg j.U.Tr same⟩

theorem Run.checked (init : j.startBirth) :
    Ten.validStep j.U.L j.U.Tr (Nineteen.decoded j.r j.h) e.x e.v ∧
    (Twenty.guarded j.r j.h e.x e.a true →
      Ten.atomic j.U.L j.U.Tr j.s.next.B (Twenty.times j.s)
        (Nineteen.decoded j.r j.h) e.x e.u e.v) := by
  have safe : protectedReads j.r j.h :=
    fun _ _ => Nineteen.transparent j.r j.h j.gridline j.ground.regular
      (j.guarded_handover (owner.room g) init)
  let eval := Twenty.evaluation (owner.design g).program (owner.frame g j.n) j.r j.h
    (owner.uniformAt g j.n).1 (owner.uniformAt g j.n).2 e.before (Run.work owner g e out run)
  exact ⟨Twenty.legal_pair j.r j.h e.x e.a e.v e.u j.gridline safe e.openAt e.event eval,
    fun wide => Twenty.atomic_pair j.r j.h e.x e.a e.v e.u j.gridline safe e.openAt e.event eval
      (Run.observed owner g e out run wide _ _)⟩

end Cycle

end
end Gacs.Paper.Frontier.WorkBand
