module

public import Cont.Dry

/-! A complete dry row is a cohort in the sense of §19.5, from the settling time on. The settling time in numbers. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m : ℕ} {t u w : Time} {dir : Bool}

/-- Every inner pair of the claimed body is linked. -/
def whole (j : Stage p d) (z : ℤ) (a n : ℕ) : Prop := ∀ i : ℤ, 0 ≤ i → i < (j.s.Q:ℤ)-1 → touch j z a n i

/-- No member holds a claim of this body. -/
def bare (j : Stage p d) (z : ℤ) (t : Time) : Prop := ∀ i, ¬claim j z i t

theorem pt_place (j : Stage p d) (z : ℤ) (i : ℕ) : Nineteen.place j.s z i = pt j z i := rfl

theorem two_le (j : Stage p d) : 2 ≤ j.s.Q := by have := (Twelve.stages j.s).1; omega

theorem whole.claims {n : ℕ} (w : whole j z a n) {k : ℤ} (k0 : 0 ≤ k) (kQ : k < j.s.Q) : claim j z k (date a n) := by
  have := two_le j
  rcases lt_or_ge (k+1) (j.s.Q:ℤ) with q|q
  · exact (w k k0 (by omega)).1
  · have := (w (k-1) (by omega) (by omega)).2.1
    rwa [show k-1+1 = k by ring] at this

/-- A whole row is a cohort: the reader sees a full body of members with the addresses of this base. -/
theorem whole.cohort (h : whole j z a n) : Nineteen.cohort j.r j.h z (date a n) := by
  have two := two_le j
  change ∀ i : ℤ, 0 ≤ i → i < (j.s.Q:ℤ)-1 → _ at h
  have on (i : ℕ) (l : i < j.s.Q) : claim j z i (date a n) := by
    rcases Nat.lt_or_ge (i+1) j.s.Q with q|q
    · exact (h i (by omega) (by omega)).1
    · have := (h ((i:ℤ)-1) (by omega) (by omega)).2.1
      rwa [show (i:ℤ)-1+1 = i by ring] at this
  have live (i : ℕ) (l : i < j.s.Q) : (stateRow j.r j.h z (date a n) i).kind.live := by
    rw [show (stateRow j.r j.h z (date a n) i).kind = .member from (on i l).1]; trivial
  refine ⟨⟨⟨live,fun i (l : i+1 < j.s.Q) => ?_⟩,fun i (l : i < j.s.Q) => ?_⟩,fun i l => ⟨(j.ground.letters _ (live i l)).1,(on i l).1⟩⟩
  · have c := (h i (by omega) (by omega)).2.2
    change siblings (atCell j.A ⟨pt j z i,_⟩) (atCell j.A ⟨Gap15.near j.A (pt j z i) true,_⟩) true at c
    rw [near_right] at c
    change siblings (atCell j.A ⟨Nineteen.place j.s z i,_⟩) (atCell j.A ⟨Nineteen.place j.s z (i+1),_⟩) true
    rw [pt_place,pt_place,show (((i+1:ℕ):ℤ)) = (i:ℤ)+1 by push_cast; ring]
    exact c
  · change (stateRow j.r j.h z (date a n) i).addr.val%(j.s.Q:ℤ) = i
    rw [show (stateRow j.r j.h z (date a n) i).addr.val = (i:ℤ) from (on i l).2]
    exact Int.emod_eq_of_lt (by omega) (by omega)

end
end Gacs.Paper.SteadyBirth
