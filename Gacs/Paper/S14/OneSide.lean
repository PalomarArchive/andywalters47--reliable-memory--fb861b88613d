module

public import Gacs.Paper.S14.Advance

/-! The growth cap of 14.15 on a sequence of
actual proposals from one end. The result pays
the size hypothesis of the subsequent computation.
Realization of such a sequence by the complete
transition law is a separate obligation. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} (r : Time) (e : Ends s) (j : Bool)

inductive Added : ℕ → Ends s → Prop
  | zero : Added 0 e
  | more {n : ℕ} {a b : Ends s} (x : Sprout s)
      (seq : Added n a) (head : x.addr = a j) (len : x.size = report e)
      (ask : armIntent x r j = some .germ)
      (step : (b j).val = x.addr.val + sign j) (other : b (!j) = a (!j)) :
      Added (n+1) b

/-- After n such single-end offers are realized,
the opposite end is unchanged, the inclusive count
increases by n, and the new reach is at most the
previous size field. -/
theorem one_side (c : coversCenter e) (n : ℕ) {g : Ends s} (p : Added r e j n g) :
    g (!j) = e (!j) ∧ population g = population e + n ∧
    coversCenter g ∧ spanTo g j ≤ (report e).val := by
  induction p with
  | zero =>
    have h := (count_germ e c).1
    have u := (reported e c).1
    have z : 0 ≤ spanTo e (!j) := abs_nonneg _
    refine ⟨rfl,by simp,c,?_⟩
    cases j <;> simp at z <;> omega
  | @more n a b x p h l v k o ih =>
    obtain ⟨i,m,d⟩ := arm_destination x r j v
    have r' : (b (!j)).val = (a (!j)).val := congrArg Subtype.val o
    refine ⟨o.trans ih.1,?_,?_,?_⟩
    · have y := ih.2.1
      rw [h] at k
      cases j <;> simp [population,measureSize,sign] at y r' k ⊢ <;> omega
    · have y := ih.2.2.1
      rw [h] at k
      cases j <;> simp [coversCenter,sign] at y r' k ⊢ <;> omega
    · unfold spanTo
      rw [k,← m]
      rw [l] at d
      exact d

/-- The next computation can charge at most
twice the old size, and never more than 5Q. -/
theorem next_size (c : coversCenter e) (n : ℕ) {g : Ends s} (p : Added r e j n g) :
    (report g).val = (report e).val+n ∧ (report g).val ≤ 2*(report e).val ∧
      (report g).val ≤ 5*s.Q ∧ n ≤ (report e).val := by
  obtain ⟨o,b,k,d⟩ := one_side r e j c n p
  have u := (reported e c).1
  have v := (reported g k).1
  have t := (count_germ e c).1
  have z := (count_germ g k).1
  have h : spanTo g (!j) = spanTo e (!j) := by simp [spanTo,o]
  have q : 0 ≤ spanTo e j := abs_nonneg _
  cases j <;> simp only [Bool.not_true,Bool.not_false] at h <;> omega

/-- The numerical part of the half-loss argument
on pp.136 and 210. An attacker starting at least
four fifths as large and gaining half the victim's
size is now strictly over five quarters of it. -/
theorem gained_half (x y z : ℕ) (p : 0 < x)
    (h : 4*x ≤ 5*y) (g : x ≤ 2*z) : 5*x < 4*(y+z) := by omega

end
end Gacs.Paper.Fourteen
