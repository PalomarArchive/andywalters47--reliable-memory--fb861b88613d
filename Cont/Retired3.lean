module

public import Cont.Retired2

/-! **The retired row of a task-free work period ends bare**, under the speed limit `Brisk` alone. `Thaw` and the whole
rows before the fresh date come from the stretch and from the clean band (`thawed_rim`): the band has to last to the end
of the speed limit only, because after it the row is not whole any more. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Frontier Stage Stage.Pending Stage.Ballot Stage.Doom WorkBand WorkBand.Cycle
open scoped Classical ENNReal
noncomputable section

section strip
variable {p : Design} {d : ℝ} {j : Stage p d} {z : ℤ} {a N n m₀ w₀ T : ℕ} {t t' lo : Time}

theorem cohort_congr (e : ∀ x, j.A.h x t = j.A.h x t') (c : Nineteen.cohort j.r j.h z t') :
    Nineteen.cohort j.r j.h z t := by
  have E : stateRow j.r j.h z t = stateRow j.r j.h z t' := by
    funext i
    unfold stateRow
    rw [show j.h (Nineteen.place j.s z i) t = j.h (Nineteen.place j.s z i) t' from e _]
  refine ⟨by rw [E]; exact c.1,fun i l => ⟨?_,by rw [E]; exact (c.2 i l).2⟩⟩
  rw [show j.h (Nineteen.place j.s z i) t = j.h (Nineteen.place j.s z i) t' from e _]
  exact (c.2 i l).1

/-- A full row of members at a date is a whole row. -/
theorem whole_of_cohort (c : Nineteen.cohort j.r j.h z (date a n)) : whole j z a n := by
  have two : 2 ≤ j.s.Q := by have := (stages j.s).1; omega
  have claimAt (i : ℕ) (on : i < j.s.Q) : claim j z (i:ℤ) (date a n) := by
    have own : Gap15.belonging j.A z (Nineteen.place j.s z i) (date a n) :=
      ⟨sub_eq_iff_eq_add.mpr (j.cohort_resident c on).2.2,(c.2 i on).2⟩
    exact ⟨own.2,Doom.raw own⟩
  intro k k0 kQ
  obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le k0
  have s := c.1.1.2 i (show i+1 < j.s.Q by omega)
  refine ⟨claimAt i (by omega),?_,?_⟩
  · have := claimAt (i+1) (by omega)
    rwa [show (((i+1:ℕ):ℤ)) = (i:ℤ)+1 by push_cast; ring] at this
  · change siblings (atCell j.A ⟨pt j z i,_⟩) (atCell j.A ⟨Gap15.near j.A (pt j z i) true,_⟩) true
    rw [near_right]
    change siblings (atCell j.A ⟨Nineteen.place j.s z i,_⟩) (atCell j.A ⟨Nineteen.place j.s z (i+1),_⟩) true at s
    rw [pt_place,pt_place,show (((i+1:ℕ):ℤ)) = (i:ℤ)+1 by push_cast; ring] at s
    exact s

/-- **`Thaw` from a clean rim.** The rim and the pitches of the row are clean from lo to the end of the strip, the row is
full from lo to the date w₀, and m₀ is more than 2817 upper dwells after lo. -/
theorem band_thaw (dry : j.rimClear z lo (date a N)) (safe : j.pitchGuard z lo (date a N))
    (rows : ∀ t ∈ Set.Icc lo (date a w₀), Nineteen.cohort j.r j.h z t) (mat : lo+2817*j.s.high < date a m₀) :
    Thaw j z a w₀ m₀ N := by
  intro n mn nN wh
  have Q := (stages j.s).1
  have mid : center j.s = ((j.s.Q/2:ℕ):ℤ) := by unfold center; omega
  have all (t : Time) (ht : t ∈ Set.Icc lo (date a n)) : Nineteen.cohort j.r j.h z t := by
    rcases le_total t (date a w₀) with l|l
    · exact rows t ⟨ht.1,l⟩
    · obtain ⟨i,wi,ie,_,s⟩ := grid_of (j := j) l ht.2
      exact cohort_congr s (wh i wi ie).cohort
  have late : lo+2817*j.s.high < date a n := mat.trans_le (date_le.mpr mn)
  have c := all (date a n) ⟨le_self_add.trans late.le,le_rfl⟩
  have cold := j.thawed_rim (fun x r v l h => dry x r v l (h.trans (date_le.mpr nN)))
    (fun k kQ w hw => safe k kQ w ⟨hw.1,hw.2.trans (date_le.mpr nN)⟩) all late le_rfl
    (j.rim_self (k := j.s.Q/2) (by omega)) (j.cohort_resident c (by omega))
  rw [mid]
  exact cold

end strip

section receiver
variable (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {z : ℤ} {c T : Time}

end receiver
end
end Gacs.Paper.SteadyBirth
