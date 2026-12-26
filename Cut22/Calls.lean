module

public import Gacs.Paper.S17.ApertureContacts
public import Gacs.Paper.S17.Inward
public import Cut22.Causes

/-! What one real call of a surviving member can do to its mark and to its load, in terms of the actual
neighbors at the date of the read. -/

@[expose] public section

namespace Gacs.Paper.Contested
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

/-- The service law on one physical read. -/
theorem call_step (c : ClearClock f q) (r : PhysicalRead A x u t) (m : member A x u) (n : member A x t) :
    Gap15.clearStep (heard f x u) (f.delay (A.h x u)) (c.wait (A.h x u)) =
      ((f.repair (A.h x t)).healing,(f.repair (A.h x t)).decaying,f.delay (A.h x t),c.wait (A.h x t)) := by
  obtain ⟨i,_,same,e⟩ := c.update _ _ r.called (live_of (f:=f) m) (live_of (f:=f) n)
  rw [same ⟨_,_,rfl⟩] at e
  exact e

/-- A mark appears only at a read with an open side or a higher neighbor load. -/
theorem call_mark (c : ClearClock f q) (r : PhysicalRead A x u t) (m : member A x u) (n : member A x t)
    (new : markAt f x t = true) :
    anyExposed (heard f x u) ∨ Fourteen.higher (heard f x u) := by
  by_contra h
  rw [not_or] at h
  have e := congrArg (fun z => z.2.1) (call_step c r m n)
  change (Gap15.repairControl _ _).2.1 = markAt f x t at e
  rw [Gap15.clear_mark _ _ h.1 h.2,new] at e
  cases e

/-- A mark goes away only at a read with no open side and no higher neighbor load. -/
theorem call_clear (c : ClearClock f q) (r : PhysicalRead A x u t) (m : member A x u) (n : member A x t)
    (old : markAt f x u = true) (new : markAt f x t = false) :
    ¬anyExposed (heard f x u) ∧ ¬Fourteen.higher (heard f x u) := by
  rw [←not_or]
  intro h
  have e := congrArg (fun z => z.2.1) (call_step c r m n)
  change (Gap15.repairControl _ _).2.1 = markAt f x t at e
  rw [Gap15.keep_mark _ _ h old,new] at e
  cases e

/-- The load of a survivor changes only to zero, at a read of the same clean kind. -/
theorem call_load (c : ClearClock f q) (r : PhysicalRead A x u t) (m : member A x u) (n : member A x t)
    (new : loadAt f ⟨x,t⟩ ≠ loadAt f ⟨x,u⟩) :
    loadAt f ⟨x,t⟩ = 0 ∧ ¬anyExposed (heard f x u) ∧ ¬Fourteen.higher (heard f x u) := by
  have e := congrArg (fun z => z.1.val) (call_step c r m n)
  change (if (waitStep (decide (¬anyExposed (heard f x u) ∧ ¬Fourteen.higher (heard f x u)))
    (c.wait (A.h x u))).1 then (0:Reach) else (f.repair (A.h x u)).healing).val = loadAt f ⟨x,t⟩ at e
  split at e
  · rename_i fire
    refine ⟨e.symm,?_⟩
    by_contra h
    simp [h,waitStep] at fire
  · exact (new e.symm).elim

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
end Gacs.Paper.Contested
