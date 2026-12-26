module

public import Gacs.Paper.S17.WarmSite

/-! §17.2. Two paid observation dwells on one genuine repaired colony. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

variable {r : Rims j.s}

/-- Once the end of the paid beam interval is in view, every
pair is linked throughout both observation dwells. Clock
preservation on old or installed edges uses the physical rule. -/
theorem RepairSite.joins (q : j.RepairSite x a r) (f : funded j.s)
    (safe : j.watchedRow x (purged j.A a) (j.warmEnd a r))
    (date : t ∈ Set.Icc (j.observeAt a r) (j.warmEnd a r)) (on : k+1 < j.s.Q) :
    joint j.A x t k := by
  have current : settledAt j.A a r ≤ t := le_self_add.trans date.1
  by_cases c : k+1 < r.L ∨ r.R ≤ k
  · exact (q.old k on c).carries f safe q.front.steady on current date.2
  by_cases issued : entryEdge j.A x (purged j.A a) (settledAt j.A a r) k
  · exact grant_carries f safe q.front.steady on issued current date.2
  have seam : seamAt j.A x r (purged j.A a) (settledAt j.A a r) k :=
    ⟨on,by omega,by omega,issued⟩
  have ready := q.filled f safe
  obtain ⟨l,h,u⟩ := ready.bounds (j.protocol f) seam
  rcases q.meet k seam (fun _ => ready.unique (j.protocol f) seam) l h u with prev|now
  · exact prev.carries f safe q.front.steady on current date.2
  exact now.closes (grid p.qread j.w j.n)
    (by rw [add_assoc]; exact date.1) (by rw [add_assoc]; exact date.2)

/-- The repaired colony has all its actual members, addresses
and sibling links, without requiring a common-period premise
or any writability on unrelated tracks. -/
theorem RepairSite.domain (q : j.RepairSite x a r) (f : funded j.s)
    (safe : j.watchedRow x (purged j.A a) (j.warmEnd a r))
    (date : t ∈ Set.Icc (j.observeAt a r) (j.warmEnd a r)) :
    addressed j.A x t := by
  have current : settledAt j.A a r ≤ t := le_self_add.trans date.1
  have full := q.front.placed j.fills j.writesFace (j.protocol f)
    (after_rounds.trans current) date.2
  refine ⟨⟨⟨?_,fun _ h => q.joins f safe date h⟩,?_⟩,full⟩
  · intro i on
    have m : (Seventeen.row j.A x t i).kind = .member := (full i on).1
    simp [m,Kind.live]
  intro i on
  have z : (Seventeen.row j.A x t i).addr.val = i := (full i on).2
  rw [Twelve.index,z,Int.emod_eq_of_lt (by omega) (by omega)]

end Stage

end
end Gacs.Paper.Frontier

