module

public import Gacs.Paper.Gap15.PayPoint

/-! G, 15.16. Identify the physical neighbor responsible for each required break in an opposing arm. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Fields A}
    {n : ℕ} {b : Boundary p n}

variable {v : Event} {t : Time} {x : ℤ} {j : Bool}

/-- On an adjacent input the port is exactly one physical
width away, including fields not projected into the cell. -/
theorem contactSite (h : (Fields.nearby (A := A) x t).adjacent j = true) :
    (Fields.nearby (A := A) x t).side j = A.h (near A x j) t := by
  unfold Fields.nearby at *
  by_cases z : ∃ y, Ten.neighbor A.M.L A.M.B (atTime A.h t) x j y
  · simp only [Ten.neighborhood,Ten.port,dite_eq_left z,decide_eq_true_eq] at h ⊢
    rw [h.1]; rfl
  simp [Ten.neighborhood,Ten.port,z] at h

/-- A discharge strictly inside the colony has to see a
physical sibling on the given side. The sibling carries at
most the old load of the member that cleared. -/
theorem Release.contact (h : Release p v t)
    (edge : ¬legitimate (atCell A v) j) :
    siblings (atCell A v) (atCell A ⟨near A v.x j,v.t⟩) j ∧
    loadAt p ⟨near A v.x j,v.t⟩ ≤ loadAt p v := by
  let i := Fields.nearby (A := A) v.x v.t
  have here : (repairCells (p.input i)).center = atCell A v := by
    change (p.repair i.center).toActor.toCell = _
    rw [p.actor]; rfl
  have both : Thirteen.paired (repairCells (p.input i)) j := by
    by_contra k
    exact h.paired ⟨j,by rw [here,h.kind]; trivial,k,by rwa [here]⟩
  have eq : i.side j = A.h (near A v.x j) v.t := contactSite (A := A) both.1
  have next : (repairCells (p.input i)).side j = atCell A ⟨near A v.x j,v.t⟩ := by
    change (p.repair (i.side j)).toActor.toCell = _
    rw [p.actor,eq]; rfl
  refine ⟨by rw [←here,←next]; exact both.2,?_⟩
  by_contra! large
  refine h.level ⟨j,fun q => edge (by rw [←here]; exact Or.inl q),?_⟩
  change loadAt p v < (p.repair (i.side j)).healing.val
  rw [eq]
  exact large

/-- A member with both successor and predecessor indices
has no protected end, irrespective of the rest of the row. -/
theorem noEnd (k : (atCell A v).kind = .member)
    (l : 0 < addrAt A v) (r : addrAt A v + 1 < s.Q) (j : Bool) :
    ¬legitimate (atCell A v) j := by
  have eq : index (atCell A v).toHead = addrAt A v := Int.emod_eq_of_lt l.le (show addrAt A v < s.Q by omega)
  simp only [legitimate,k,endCell,eq,Kind.extension]
  cases j <;> simp [endAddr] <;> omega

/-- In particular, a release seen in the interior has to join
on its right to an older or equally loaded sibling. -/
theorem Release.joinRight (h : Release p v t)
    (l : 0 < addrAt A v) (r : addrAt A v + 1 < s.Q) :
    joined A (v.x + A.M.B) v.t ∧ loadAt p ⟨v.x+A.M.B,v.t⟩ ≤ loadAt p v := by
  have f := h.contact (noEnd h.kind l r true)
  unfold joined
  rw [add_sub_cancel_right]
  exact f

end
end Gacs.Paper.Gap15
