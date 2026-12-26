module

public import Gacs.Paper.Uniform.LiveSwitch

/-! §§19–20. The scalar arm is inactive on every old Compute
job and on a nonmember. The physically issued fallback is identical. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Protection
open Twelve

theorem before {s : Level} {x : Face} (lo : x.age < s.process)
    (n : ℕ) (f : Need → Rows) (i : ℤ) (d u : ℕ) (b : Orders) :
    route n f ⟨s,i,d⟩ x u b = b := by
  have off : ¬(begin (⟨s,i,d⟩ : Visit) ≤ x.age ∧ x.age < endAt ⟨s,i,d⟩) :=
    fun t => lo.not_ge (le_trans (Nat.le_add_right _ _) t.1)
  simp only [route,decide_eq_false off,Bool.and_false,Bool.false_eq_true,ite_false]

/-- Outside its own window the arm is the fallback, for any member or nonmember. -/
theorem outside {w : Visit} {x : Face} (off : ¬(begin w ≤ x.age ∧ x.age < endAt w))
    (n : ℕ) (f : Need → Rows) (u : ℕ) (b : Orders) : route n f w x u b = b := by
  rw [route,ite_eq_right (by
    rw [Bool.and_eq_true,decide_eq_true_eq]
    exact fun h => off h.2)]

theorem absent {x : Face} (gone : x.member = false)
    (n : ℕ) (f : Need → Rows) (v : Visit) (u : ℕ) (b : Orders) : route n f v x u b = b := by
  simp only [route,gone,Bool.false_and,Bool.false_eq_true,ite_false]

end Gacs.Paper.Uniform.Live.Protection

