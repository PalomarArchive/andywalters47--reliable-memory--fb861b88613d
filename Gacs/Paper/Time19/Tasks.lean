module

public import Gacs.Paper.Time19.TaskGoal

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

theorem fromBirth : FromBirth := by
  intro birth g m n x a
  dsimp only
  intro w allowed
  let j : Stage (installed g) g.val := ⟨m,n,w,allowed.1,allowed.2.1⟩
  exact fun _ _ => Nineteen.transparent j.r j.h (Nineteen.grid (installed g).qread j.w j.n) j.ground.regular
    (j.guarded_handover (Assembly.receiver.room g) (birth g j))

theorem fromTasks : FromTasks := by
  intro birth clear struck
  have safe := fromBirth birth
  refine fromSource safe ?_
  intro g m n x a
  dsimp only
  intro w allowed u v guard
  let j : Stage (installed g) g.val := ⟨m,n,w,allowed.1,allowed.2.1⟩
  have snap := Twenty.snapshot j.r j.h (Nineteen.grid (installed g).qread j.w j.n) (safe g m n x a w allowed)
    (x:=x) (a:=a) (u:=u) (v:=v) (j:=false) guard.1 guard.2.1
  let e : j.Task := ⟨x,a,u,v,guard.1,guard.2.1,snap⟩
  change Paid g e
  exact e.covered (clear g j e (birth g j) allowed.2.2.1 guard.2.2)
    (struck g j e (birth g j) allowed.2.2.1 guard.2.2)

end
end Gacs.Paper.Frontier.Time19
