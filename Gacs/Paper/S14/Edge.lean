module

public import Gacs.Paper.S14.Extend

/-! Two end-address checks for the actual guard
of 14.7, using D13.8 and D14.9. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)

variable {s : Level} (u : Input (Actor s)) (j : Bool)

/-- The first site of either new arm lies at
the backward end of its own colony. -/
theorem new_boundary (x : Head s)
    (a : x.addr.val = endAddr s j + sign j) : endCell (!j) x := by
  have q := (stages s).1
  unfold endCell index
  rw [a]
  cases j <;> simp [sign,endAddr]
  have e : ((-1:ℤ)+s.Q)%s.Q = (-1:ℤ)%s.Q := by
    rw [Int.add_emod,Int.emod_self,add_zero,Int.emod_emod]
  rw [← e,Int.emod_eq_of_lt (by omega) (by omega)]; omega

/-- The first new arm cell cannot send the
next outward offer under the printed depth test.
The presence of the original donor cannot change
this conclusion. Applies on either side. -/
theorem first_stops (g : Bool)
    (a : u.center.addr.val = endAddr s j + sign j) :
    propose u j g ≠ some (ext g j) := by
  rw [Ne,offers]
  exact fun h => h.2.1.2 (new_boundary j _ a)

/-- At the last legal channel address of p.115,
the outward endcell test in 14.7 does not fire. -/
theorem channel_short (x : Head s)
    (a : x.addr.val = (if j then 2*(s.Q:ℤ)-2 else -(s.Q:ℤ)+1)) :
    ¬endCell j x := by
  have q := (stages s).1
  unfold endCell index
  rw [a]
  cases j
  · simp only [endAddr,Bool.false_eq_true,ite_false]
    have e : ((-(s.Q:ℤ)+1)+s.Q)%s.Q = (-(s.Q:ℤ)+1)%s.Q := by
      rw [Int.add_emod,Int.emod_self,add_zero,Int.emod_emod]
    rw [← e,Int.emod_eq_of_lt (by omega) (by omega)]; omega
  · simp only [endAddr,ite_true]
    have e : ((s.Q:ℤ)-2+s.Q)%s.Q = ((s.Q:ℤ)-2)%s.Q := by
      rw [Int.add_emod,Int.emod_self,add_zero,Int.emod_emod]
    rw [show 2*(s.Q:ℤ)-2 = (s.Q:ℤ)-2+s.Q by omega,e,
      Int.emod_eq_of_lt (by omega) (by omega)]; omega

/-- Given a backing sibling and an active call
there, the offered next channel would be illegal
under that same address limit. This is a local test,
not a claim of reachability past the earlier stop. -/
theorem bad_channel (a : u.center.addr.val =
    (if j then 2*(s.Q:ℤ)-2 else -(s.Q:ℤ)+1))
    (k : u.center.kind = .channel j)
    (h : active u j false) (b : interior u (!j)) :
    propose u j false = some (.channel j) ∧
      ∀ x : Head s, x.addr.val = u.center.addr.val + sign j →
        x.kind = .channel j → ¬Twelve.legal x := by
  refine ⟨(offers _ _ false).mpr
    ⟨h,b,Or.inl ⟨Or.inl k,channel_short _ _ a⟩⟩,?_⟩
  intro x m e
  cases j <;> simp only [Twelve.legal,e,sign,Bool.false_eq_true,ite_false,ite_true] at a m ⊢ <;>
    omega

end
end Gacs.Paper.Fourteen
