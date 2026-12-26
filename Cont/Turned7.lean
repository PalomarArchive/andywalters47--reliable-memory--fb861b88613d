module

public import Cont.Turned6

/-! **No bad letter between the pitches of a clean strip.** The guard of a pitch at a date covers the sites from two pitches
below it to three above, so nothing bad stands strictly between it and either neighbour pitch. `Clean.sight_clear`: the
hypothesis `Sight.clear` holds on a clean strip, for every direction; no condition on the end pitches is needed. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n i : ℕ} {D dir : Bool}

/-- A guarded site has no bad letter between itself and a neighbour pitch. -/
theorem guard_clear {x : ℤ} {v : Time} (g : guard j.A.M j.A.h x v true) : ¬shadow j.A x dir v := by
  rintro ⟨y,st,bad⟩
  have hp : (0:Time) < j.A.M.P.upper := by
    have : (0:Time) < ((highN j.s:ℕ):Time) := Nat.cast_pos.mpr ((low_pos j.s).trans_le (low_high j.s))
    exact this
  refine g v le_rfl le_self_add v ⟨lt_add_of_pos_right _ (mul_pos two_pos hp),le_self_add⟩ ⟨y,?_,bad⟩
  rw [Ten.in_I]
  have B0 : (0:ℤ) ≤ (j.A.M.B:ℤ) := Int.natCast_nonneg _
  unfold Ten.straddles Gap15.near Ten.shift at st
  cases dir <;> simp only [Bool.false_eq_true,ite_false,ite_true] at st ⊢ <;> omega

namespace Clean
variable (C : Clean j z a N)
include C

theorem no_shadow (k0 : -2 ≤ k) (kQ : k ≤ j.s.Q+1) (nN : n ≤ N) : ¬shadow j.A (pt j z k) dir (date a n) :=
  guard_clear (C.tests k k0 kQ (date a n) ((date_le.mpr (Nat.zero_le _)).trans le_self_add) (date_le.mpr nN)).2

/-- **`Sight.clear` on a clean strip.** -/
theorem sight_clear (D : Bool) (i n : ℕ) (iQ : i+1 < j.s.Q) (nN : n ≤ N) :
    ¬shadow j.A (pt j z (spot j D i)) D (date a n) ∧ ¬shadow j.A (pt j z (spot j D (i+1))) (!D) (date a n) := by
  obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) (show i < j.s.Q by omega)
  obtain ⟨l0,lQ⟩ := spot_in (j := j) (D := D) iQ
  exact ⟨C.no_shadow (by omega) (by omega) nN,C.no_shadow (by omega) (by omega) nN⟩

end Clean
end
end Gacs.Paper.SteadyBirth
