module

public import Gacs.Paper.S14.Backwards

/-! The single disputed step in the p.142 explanation.
Both rear Frozen signs agree. Measured depth can
be the true depth. Neither clock is near a cut. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)
variable (s : Level) (p : ℤ → Pin) (d : Bool → Depth)

/-- At the age drop the modular offsets are
minus one and zero. In particular the product
test in Algorithm 14.23 passes. -/
theorem unit_drop :
    toNeighbor (sample s p 0) true = -1 ∧ toNeighbor (sample s p 0) false = 0 := by
  refine ⟨?_,(offset_zero _ _).mpr rfl⟩
  change offset (early s true) (early s false) = -1
  have e := stages s
  rw [direct_offset _ _ (by simp [early]; omega) (by simp [early])]
  simp [early]

/-- One modular decrement at age one
gives exactly age zero. -/
theorem step_to_zero : adjust (early s true) (-1) = early s false := by
  have : NeZero s.U := ⟨by have := stages s; omega⟩
  apply Fin.ext
  simp [adjust,early,show (-1:ℤ).sign = -1 by decide]

/-- The right request is enabled. The selected
age becomes zero, even though the old left
neighbor has the same age as the focal site. -/
theorem shear_call (y : 0 < (p 0).val) (m : 0 < (p (-1)).val)
    (l : 1 < (d false).val) :
    syncRequest (sample s p 0) d true ∧
    (healSync (sample s p 0) d).age = early s false := by
  have a : syncRequest (sample s p 0) d true := by
    refine ⟨y,mul_pos m y,l,?_⟩
    rw [(unit_drop s p).1]
    simp [(unit_drop s p).2]
  refine ⟨a,?_⟩
  rw [selected_sync _ _ _ a,(unit_drop s p).1]
  exact step_to_zero s

/-- The affected pair were siblings before.
After simultaneous application both are still
live members with no cut, but are no longer
siblings. This directly tests the promise on p.142. -/
theorem shear_breaks (b : Bool → Depth) (y : 0 < (p 0).val)
    (m : 0 < (p (-1)).val) (l : 1 < (d false).val) :
    let x := healSync (sample s p 0) d
    let w := healSync (sample s p (-1)) b
    siblings (slope s p 0) (slope s p (-1)) false ∧
    w = slope s p (-1) ∧ x.kind = .member ∧ w.kind = .member ∧
    x.age.val = 0 ∧ w.age.val = 1 ∧
    ¬cut s (slope s p 0).age.val ∧ ¬siblings x w false := by
  have g : healSync (sample s p (-1)) b = slope s p (-1) := by
    apply equal_ages
    intro j
    cases j <;> rfl
  have h : (healSync (sample s p 0) d).age.val = 0 :=
    congrArg Fin.val (shear_call s p d y m l).2
  obtain ⟨e,k⟩ := slope_link s p 0 (by decide)
  have t := stages s
  dsimp only
  rw [g]
  refine ⟨e.2,rfl,rfl,rfl,h,rfl,?_,?_⟩
  · change (1:ℕ) ≠ s.U - 1; omega
  · intro a
    exact wrong_order s (healSync (sample s p 0) d) _ k h rfl (link_facts _ _ _ a).1

end
end Gacs.Paper.Fourteen
