module

public import Gacs.Paper.S17.RidgeLaunch

/-! §17.2. Contact from either direction of service survives the pending clock calls. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}
variable {r : Bool} {y : ℤ} {u : Time} {n : ℕ}

/-- Paired control ports are equivalent to a real sibling observation
on a tested pair of members. -/
theorem contact_test (left : member j.A x t) (right : member j.A (near j.A x r) t)
    (ok : guard j.M j.h x t true) :
    Thirteen.paired (Control.cells (j.readControl x t)) r ↔ j.contact x r t := by
  obtain ⟨adj,eq⟩ := j.contact_at left right ok
  change (j.readControl x t).side r = _ at eq
  change (j.readControl x t).adjacent r ∧
    siblings (j.occupant x t) ((j.readControl x t).side r).2.repair.toCell r ↔ _
  rw [eq]
  exact ⟨fun h => h.2,fun h => ⟨adj h.2.2.2.1,h⟩⟩

/-- A newly repaired member that touches a continuous, tested older
neighbor cannot lose it until a real death. The latter need not be
the parent and their opening ages may be arbitrary. -/
theorem seam_locked (f : funded j.s) (old : MemberRun j.A x a b)
    (young : MemberRun j.A (near j.A x r) t b)
    (late : a+2*j.A.M.P.upper ≤ t)
    (born : switch j.A.h (near j.A x r) t)
    (active : 3 < (j.countAt (near j.A x r) t).val)
    (dim : ∀ z, t < z+2*j.A.M.P.upper → z < t →
      ¬seenLetter j.M.L (j.A.h (near j.A x r) z))
    (hit : u ∈ Set.Icc t b)
    (pair : Thirteen.paired (Control.cells (j.readControl x u)) r) :
    Thirteen.paired (Control.cells (j.readControl x b)) r := by
  have after : a ≤ t := le_self_add.trans late
  have pre := old.during after young.first le_rfl
  have meet := (contact_test (pre.live _ hit) (young.live _ hit) (pre.tests _ hit)).mp pair
  have h := j.open_match (pre.live _ hit) (young.live _ hit) meet
  have inward : ¬endCell r (j.A.F (j.A.h x t)).toHead := by
    have interior := not_end h
    unfold endCell index at interior ⊢
    rw [j.stored f pre hit.1 hit.2] at interior
    exact interior
  obtain ⟨warm,prior⟩ := prior_start old late young.first inward dim f
  have final : b ∈ Set.Icc t b := ⟨young.first,le_rfl⟩
  exact (contact_test (pre.live _ final) (young.live _ final) (pre.tests _ final)).mpr
    (joined_until f pre young prior (j.after_birth born) warm (active_start active born) hit meet)

end Stage

end
end Gacs.Paper.Frontier
