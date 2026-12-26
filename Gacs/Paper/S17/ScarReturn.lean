module

public import Gacs.Paper.S17.ScarBands

/-! §17.2(2). A fixed 96-pitch inspection can be reversed while the displaced nonmember is held. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground)
open Gap15 (Protocol)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t b : Time}
    {r : Rims s} {f : Gap15.Fields A} {z : Issuer s A.M} {p : Portal s A.M}

open Fifteen
namespace Locus
variable {y o : ℤ} {j : Bool} {k : ℕ}

/-- Select a direction from the actual wrapped address of
a late arm or germ. This never asks to pass its colony end. -/
theorem choose_side (A : Scene s S D) (x : ℤ) (t : Time)
    (wide : 200 ≤ s.Q) :
    ∃ j, Approach A (Twelve.colony x (atCell A ⟨x,t⟩).toHead)
      x ((ray s x j).place 96) t j 96 := by
  have inner : innerAddr s (Locus.residue A x t) := (located x _).1
  unfold innerAddr at inner
  by_cases h : Locus.residue A x t+96 < s.Q
  · exact ⟨true,rfl,rfl,by simp only [innerAddr,sign,ite_true,mul_one];omega⟩
  exact ⟨false,rfl,rfl,by simp only [innerAddr,sign,Bool.false_eq_true,ite_false,mul_neg_one];omega⟩

/-- Holding the displaced column at its actual residue
allows precisely the reverse search, on earlier dates. -/
theorem Approach.returning (g : Approach A o x y t j k)
    (back : Twelve.colony y (atCell A ⟨y,a⟩).toHead = o) :
    Approach A o y x a (!j) k := by
  have base : y-Locus.residue A y a*s.B = o := back
  have eq : Locus.residue A y a = Locus.residue A x t+(k:ℤ)*sign j := by
    apply mul_right_cancel₀ (show (s.B:ℤ) ≠ 0 by exact_mod_cast (limits s).2.1.ne')
    have r := g.reach
    rw [add_mul]
    have u := g.base
    omega
  have flip : sign (!j) = -sign j := by cases j <;> simp [sign]
  refine ⟨back,?_,?_⟩
  · rw [flip,mul_neg,neg_mul,←sub_eq_add_neg]
    exact (eq_sub_iff_add_eq.mpr g.reach.symm)
  rw [eq,flip,mul_neg,←sub_eq_add_neg,add_sub_cancel_right]
  exact (located x _).1
end Locus

end
end Gacs.Paper.Seventeen
