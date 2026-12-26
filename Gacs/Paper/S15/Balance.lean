module

public import Gacs.Paper.S15.Wrap

/-! The identification between signed
progress in 15.7 and displayed ages needed
later, especially at pp.154–155. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {p q : Event} {ps : List Event} {E : Event → Event → Prop}

/-- The forward sum telescopes modulo U,
with no exception for a work-period cut. -/
theorem modulo (h : Chain E p ps q) :
    (ageProgress A p ps:ZMod s.U) =
      ((ageAt A q).val:ZMod s.U) - ((ageAt A p).val:ZMod s.U) := by
  have : NeZero s.U := ⟨by have := long_age s; omega⟩
  induction h with
  | nil => simp [ageProgress]
  | @step p r q ps _ _ ih =>
    have e : (ageStep A p r:ZMod s.U) =
        ((ageAt A r).val:ZMod s.U) - ((ageAt A p).val:ZMod s.U) :=
      (Eight.representative _).2.2
    rw [ageProgress,Int.cast_add,e,ih]
    ring

/-- When the starting age plus progress
lies in the permitted age interval, it gives
the displayed ending age as an integer. -/
theorem before_cut (h : Chain E p ps q)
    (a : 0 ≤ (ageAt A p).val + ageProgress A p ps)
    (b : (ageAt A p).val + ageProgress A p ps < (s.U:ℤ)) :
    ((ageAt A q).val:ℤ) = (ageAt A p).val + ageProgress A p ps := by
  let z : ℤ := (ageAt A p).val + ageProgress A p ps
  have c : (z.toNat:ZMod s.U) = ((ageAt A q).val:ZMod s.U) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg a,Int.cast_add,Int.cast_natCast,modulo A h]
    ring
  have l : z.toNat < s.U := by unfold z; omega
  have d := congrArg ZMod.val c
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt l,
    Nat.mod_eq_of_lt (ageAt A q).isLt] at d
  unfold z at d
  omega

/-- A series of current sibling steps has
absolute age progress at most its length.
This does not use former-sibling links. -/
theorem side_progress (h : Chain (sideways A) p ps q) :
    |ageProgress A p ps| ≤ ps.length := by
  induction h with
  | nil => simp [ageProgress]
  | @step p r q ps e _ ih =>
    obtain ⟨_,j,_,g,_⟩ := e
    have k : |ageStep A p r| ≤ 1 := sibling_offset g
    rw [ageProgress,List.length_cons]
    rw [abs_le] at k ih ⊢
    omega

/-- If every link satisfies the unit
variation test then the same estimate
holds on the full chain. -/
theorem unit_progress (h : Chain (fun i j => |ageStep A i j| ≤ 1) p ps q) :
    |ageProgress A p ps| ≤ ps.length := by
  induction h with
  | nil => simp [ageProgress]
  | step e _ ih =>
    rw [ageProgress,List.length_cons]
    rw [abs_le] at e ih ⊢
    omega

end
end Gacs.Paper.Fifteen
