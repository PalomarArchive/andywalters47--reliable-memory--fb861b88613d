module

public import Cont.Clearing

/-! **Old arms are gone soon.** If no arm cell of a strip ever has the age g, then the arm cells above g are a climb by themselves:
nothing below g holds them, feeds them or becomes one of them. With g = `growAt` they are gone after the last part of the work period
only, once their root is gone. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Ext
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {x o y : ℤ} {a N n m r g : ℕ} {t : Time} {D : Bool}

/-- One date changes the age of a standing arm cell by at most one. -/
theorem Site.single (S : Site j x a N) (nN : n+1 ≤ N) (old : arm j x (date a n)) (new : arm j x (date a (n+1))) :
    ageOf j x (date a (n+1)) ≤ ageOf j x (date a n)+1 := by
  by_cases st : j.A.h x (date a (n+1)) = j.A.h x (date a n)
  · have e : j.data x (date a (n+1)) = j.data x (date a n) := congrArg (fun z => (j.cell z).2) st
    unfold ageOf
    rw [e]
    omega
  obtain ⟨u,q,same⟩ := S.follows nN st new.1
  have f := j.physical (atTime j.A.h u) x _ q.called
  have e : j.data x (date a n) = (j.readControl x u).center.2 := congrArg (fun z => (j.cell z).2) same.symm
  have up : tread (j.data x (date a (n+1))) ≤ tread (j.data x (date a n))+1 := by
    rw [e]
    refine tread_step f ?_ new.1 new.2
    rw [←e]; exact old.1
  have l := tread_low (j.data x (date a (n+1)))
  have h := tread_high (j.data x (date a n))
  unfold ageOf
  omega

/-- The ages of two siblings differ by at most one, away from the cut. -/
theorem layer_of {s : Level} {c y : Thirteen.Cell s} {dir : Bool} (h : siblings c y dir) (c0 : 0 < c.age.val)
    (low : c.age.val+1 < s.U) : c.age.val ≤ y.age.val+1 ∧ y.age.val ≤ c.age.val+1 := by
  obtain ⟨_,_,w,_,_⟩ := h
  rcases w with ⟨k,_⟩|⟨_,cross,_,_⟩
  · rcases k with ⟨_,l⟩|⟨_,l⟩ <;> unfold Thirteen.layer at l <;> omega
  · rcases cross with ⟨_,l⟩|⟨_,l⟩ <;> unfold Thirteen.cutPair at l <;> omega

/-- An arm cell of the strip above the age g. -/
def aboveAt (j : Stage p d) (o : ℤ) (D : Bool) (g a m n : ℕ) : Prop := onAt j o D a m n ∧ g < ageAt j o D a m n

end
end Gacs.Paper.SteadyBirth.Ext
