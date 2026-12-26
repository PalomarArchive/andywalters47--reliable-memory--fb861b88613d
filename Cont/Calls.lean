module

public import Gacs.Paper.S17.ApertureContacts
public import Gacs.Paper.S17.Inward
public import Cont.Causes

/-! What one real call of a surviving member can do to its mark and to its load, in terms of the actual
neighbors at the date of the read. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven Twelve Thirteen Fourteen Seventeen
open Fifteen (Scene Ground atCell)
open Gap15 (ClearClock near loadAt)
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {u t : Time}
    {f : Gap15.Fields A} {q : ℕ} {dir : Bool}

/-- The stored mark. -/
def markAt (f : Gap15.Fields A) (x : ℤ) (t : Time) : Bool := (f.repair (A.h x t)).decaying

/-- The neighborhood as the call reads it. -/
def heard (f : Gap15.Fields A) (x : ℤ) (u : Time) := f.input (Gap15.Fields.nearby (A:=A) x u)

theorem live_of (m : member A x t) : (f.repair (A.h x t)).kind.live := by
  have h : (A.F (A.h x t)).kind = .member := m
  rw [f.actor,h]
  trivial

/-- What a clean read says about the actual neighbor on a side which is not an end. -/
theorem clean_side (m : member A x u) (k : ¬endCell dir (A.F (A.h x u)).toHead)
    (h : ¬anyExposed (heard f x u)) (g : ¬Fourteen.higher (heard f x u)) :
    siblings (atCell A ⟨x,u⟩) (atCell A ⟨near A x dir,u⟩) dir ∧
      loadAt f ⟨near A x dir,u⟩ ≤ loadAt f ⟨x,u⟩ := by
  refine ⟨heardSibling (f:=f) m k h,?_⟩
  by_contra! large
  let i := Gap15.Fields.nearby (A:=A) x u
  have here : (repairCells (f.input i)).center = atCell A ⟨x,u⟩ := by
    change (f.repair i.center).toActor.toCell = _
    rw [f.actor]
    rfl
  have pair : paired (repairCells (f.input i)) dir := by
    by_contra z
    exact h ⟨dir,(member_exposed (repairCells (f.input i)) dir (by rw [here]; exact m)).mpr
      ⟨z,by rw [here]; exact k⟩⟩
  have site : i.side dir = A.h (near A x dir) u := Gap15.contactSite (A:=A) pair.1
  refine g ⟨dir,fun e => k ?_,?_⟩
  · have w := e.2
    change endCell dir (repairCells (f.input i)).center.toHead at w
    rw [here] at w
    exact w
  · change (f.repair (A.h x u)).healing.val < (f.repair (i.side dir)).healing.val
    rw [site]
    exact large

end
end Gacs.Paper.SteadyBirth
