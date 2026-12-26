module

public import Gacs.Paper.S17.WindowClock

/-! §17.2 → exchange. Eliminate the two writer-history premises from the overlapping-colony reduction. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ}
namespace Window
variable (z : Window p d) {u v t : Time} {i : ℕ}

/-- For the common physical control rule the two writer logs
follow from actual survived membership, pre-Purge reads,
physical color preservation and a final paid aperture. The scar and competing service premises remain. -/
theorem from_clocks (fund : Gap15.funded z.j.s)
    (removed : z.removed) (edges : z.oldEdges)
    (age : z.youngThrough) (live : z.inPlace) (origin : z.firstAddress)
    (src : z.sourceCheck) (port : z.portCheck) (free : z.freeCheck) (strip : z.stripCheck)
    (prior : z.oldReads) (meet : z.shoulderCheck)
    (elapsed : z.recoveryElapsed) (room : z.sightTime)
    (past : z.recoveryPast) (tail : z.sightClear) (period : z.recoveryPeriod) :
    ∃ v, z.e.old < v ∧ v ≤ z.e.now ∧ candidate z.j.r z.j.h z.e.left v := by
  exact z.from_ends fund removed edges age (z.endpoint_held live) origin src port free strip
    (z.prior_clocks fund removed edges live prior past room tail)
    (z.grant_clocks fund removed live past room tail) meet elapsed
    (le_self_add.trans room) past (z.full_view past room tail) period
    (fun x tested t l u => tail x tested t (u.trans room) l u)

end Window
end
end Gacs.Paper.Frontier
