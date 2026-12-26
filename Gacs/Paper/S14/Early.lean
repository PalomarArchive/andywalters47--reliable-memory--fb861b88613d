module

public import Gacs.Paper.S14.Drop

/-! On ages zero and one, the exact adjustment in
14.23 is either a copy of the indicated neighbor
or the old age. At an end the stored depth can
exclude one of the two directions. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)
variable {s : Level}

/-- A plus-one offset at age zero gives the actual age one. -/
theorem step_to_one (s : Level) : adjust (early s false) 1 = early s true := by
  have : NeZero s.U := ⟨by have := stages s; omega⟩
  apply Fin.ext
  simp [adjust,early,show (1:ℤ).sign = 1 by decide,ZMod.val_one_eq_one_mod]
  exact Nat.mod_eq_of_lt (by have := stages s; omega)

/-- In the two-age case, a nonzero difference
changes the age to that of the indicated site. -/
theorem small_copies (x y : Age s) (a : x.val ≤ 1) (b : y.val ≤ 1)
    (e : offset x y ≠ 0) : adjust x (offset x y) = y := by
  have g : x.val ≠ y.val := fun t => e ((offset_zero _ _).mpr (Fin.ext t))
  have m := stages s
  rw [direct_offset _ _ (by omega) (by omega)]
  by_cases l : x.val = 0
  · have f : x = early s false := Fin.ext l
    have p : y = early s true := Fin.ext (show y.val = 1 by omega)
    rw [show (y.val:ℤ) - x.val = 1 by omega,f,p]
    exact step_to_one s
  · have f : x = early s true := Fin.ext (show x.val = 1 by omega)
    have p : y = early s false := Fin.ext (show y.val = 0 by omega)
    rw [show (y.val:ℤ) - x.val = -1 by omega,f,p]
    exact step_to_zero s

variable (u : Input (Cell s)) (d : Bool → Depth)

/-- Heal-sync maps the three-letter age
neighborhood with all ages in {0,1} into {0,1}. -/
theorem small_out (k : u.center.age.val ≤ 1) (q : ∀ j, (u.side j).age.val ≤ 1) :
    (healSync u d).age.val ≤ 1 := by
  by_cases b : ∃ j, syncRequest u d j
  · obtain ⟨j,b⟩ := b
    rw [selected_sync _ _ _ b, toNeighbor,small_copies _ _ k (q j) b.2.2.2.1]
    exact q j
  · push Not at b
    simp [healSync,syncAge,b,k]

/-- The left end cannot move toward the right
neighbor with a correct measured left depth of
one. It cannot move toward an equal-age cell on
the left either. No mark-sign assumption is used. -/
theorem anchor_fixed (k : (d false).val = 1) (e : (u.side false).age = u.center.age) :
    healSync u d = u.center := by
  have l : ¬syncRequest u d false :=
    fun h => h.2.2.2.1 ((offset_zero _ _).mpr e.symm)
  have r : ¬syncRequest u d true := fun h => by
    have t : 1 < (d false).val := h.2.2.1
    omega
  simp [healSync,syncAge,l,r]

end
end Gacs.Paper.Fourteen
