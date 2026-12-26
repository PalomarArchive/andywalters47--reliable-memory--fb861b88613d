module

public import Gacs.Paper.S14.Control

/-! Algorithm 14.23. The age difference is exactly
the representative of (8.5), including its positive
tie. Depth is the stored field, not recomputed from
the current sibling relation. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)
variable {s : Level}

def offset (x y : Age s) := Eight.amod ((y.val:ZMod s.U) - (x.val:ZMod s.U))

def adjust (x : Age s) (d : ℤ) : Age s :=
  let k : ZMod s.U := (x.val:ZMod s.U) + (d.sign : ZMod s.U)
  ⟨k.val,by have : NeZero s.U := ⟨by have := stages s; omega⟩; exact k.val_lt⟩

/-- Equal ages give zero, and conversely.
No wrap-around ambiguity is hidden by equality. -/
theorem offset_zero (x y : Age s) :
    offset x y = 0 ↔ x = y := by
  have : NeZero s.U := ⟨by have := stages s; omega⟩
  unfold offset Eight.amod
  rw [ZMod.valMinAbs_eq_zero,sub_eq_zero]
  constructor
  · intro h
    have d := congrArg ZMod.val h
    rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] at d
    exact Fin.ext d.symm
  · rintro rfl; rfl

/-- For ordinary differences away from the
ambiguous endpoint, the signed remainder is the
integer difference without a wrap. -/
theorem direct_offset (x y : Age s)
    (l : -(s.U:ℤ) < ((y.val:ℤ)-x.val)*2)
    (p : ((y.val:ℤ)-x.val)*2 ≤ s.U) :
    offset x y = (y.val:ℤ)-x.val := by
  have : NeZero s.U := ⟨by have := stages s; omega⟩
  exact (ZMod.valMinAbs_spec _ _).mpr ⟨by simp,⟨l,p⟩⟩

variable (u : Input (Cell s)) (m : Bool → Depth)

def toNeighbor (j : Bool) := offset u.center.age (u.side j).age

def syncRequest (j : Bool) :=
  points u.center.frozen j ∧
  0 < (u.side (!j)).frozen.val * u.center.frozen.val ∧
  1 < (m (!j)).val ∧ toNeighbor u j ≠ 0 ∧
  0 ≤ toNeighbor u j * toNeighbor u (!j)

def syncAge :=
  if syncRequest u m false then adjust u.center.age (toNeighbor u false)
  else if syncRequest u m true then adjust u.center.age (toNeighbor u true)
  else u.center.age

def healSync : Cell s := {u.center with age := syncAge u m}

/-- A clock correction can only be requested
in one direction, with the sign given by Frozen. -/
theorem sync_unique :
    ¬(syncRequest u m false ∧ syncRequest u m true) := by
  rintro ⟨⟨a,_⟩,⟨b,_⟩⟩
  simp [points] at a b; omega

/-- The selected adjustment is exactly a
one-unit modular step towards the indicated age. -/
theorem selected_sync (j : Bool) (h : syncRequest u m j) :
    (healSync u m).age = adjust u.center.age (toNeighbor u j) := by
  cases j
  · simp [healSync,syncAge,h]
  · have n : ¬syncRequest u m false := fun b => sync_unique u m ⟨b,h⟩
    simp [healSync,syncAge,n,h]

/-- The Δ test alone forbids any Heal-sync write
on three equal ages, regardless of frozen marks and
stored depths. -/
theorem equal_ages (q : ∀ j, (u.side j).age = u.center.age) : healSync u m = u.center := by
  have h : ∀ j, ¬syncRequest u m j :=
    fun j k => k.2.2.2.1 ((offset_zero _ _).mpr (q j).symm)
  simp [healSync,syncAge,h]

/-- In particular the stalled March and Freeze
example is unchanged by the actual Heal-sync rule. -/
theorem cold_sync (s : Level) (n : ℕ) (i : ℤ) : healSync (ice s n i) m = icy s n i :=
  equal_ages _ _ (fun _ => rfl)

end
end Gacs.Paper.Fourteen
