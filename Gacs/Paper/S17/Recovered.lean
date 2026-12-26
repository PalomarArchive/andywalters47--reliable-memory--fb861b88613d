module

public import Gacs.Paper.S17.PaidFront

/-! 17.2 → 19.5 → Frontier.Healing. Resolve a displaced overlap using the actual control law with no additional exposure, warming or birth inputs. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ}
namespace Window
variable (z : Window p d)

/-- Recover a real later §19.5 candidate on this overlap.
Inputs describe the original remnants, observed lives, actual
competition, clock histories and usable recovery interval.
No terminal candidate, exposure or grant is an input. -/
theorem repaired (reserve : Gap15.funded z.j.s)
    (removed : z.removed) (edges : z.oldEdges)
    (age : z.youngThrough) (live : z.keptThrough) (addr : z.addressesThrough)
    (base : z.shoulder) (src : z.sourceCheck) (port : z.portCheck) (free : z.freeCheck) (strip : z.stripCheck)
    (old : z.edgeRead) (grants : z.grantRead) (meet : z.shoulderCheck)
    (elapsed : z.recoveryElapsed) (deadline : z.recoveryDeadline)
    (past : z.recoveryPast) (guard₀ : z.recoveryView) (period : z.recoveryPeriod)
    (ahead : TailClean z.j.s z.j.L z.j.h z.e.left z.joinedBy) :
    ∃ v, z.e.old < v ∧ v ≤ z.e.now ∧ candidate z.j.r z.j.h z.e.left v := by
  have r := z.before_seam removed edges age live addr base old grants past
  have full := z.paid_front reserve r src port free strip past
  have row₀ := full.final_row (z.j.protocol reserve) edges (z.final_logs old grants) meet
  have u : Usable z.j.r z.j.h z.j.c z.j.M z.e.left z.e.old z.joinedBy z.e.now :=
    ⟨elapsed,deadline,past,ahead,guard₀,period⟩
  exact candidate_after z.j.ok.1.1 rfl rfl z.j.ground row₀ u

/-- Only apply the window calculation after deriving an actual
displacement from the competing occupied origins. -/
theorem for_displaced (j : Stage p d)
    (repair : ∀ e : Overlap j.r j.h, ¬occupies j.s j.L j.h j.r.state e.left e.later →
      ∃ v, e.old < v ∧ v ≤ e.now ∧ candidate j.r j.h e.left v) :
    handover j.r j.h := by
  intro x y xy close v t a l m b q q' i k n h watch
  let e : Overlap j.r j.h := ⟨x,y,v,t,a,xy,close,l,m,b,q,q',i,k,n,h,watch⟩
  exact repair e (e.displaced j.ok.1.1)

end Window
end
end Gacs.Paper.Frontier
