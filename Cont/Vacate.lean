module

public import Cont.Cluster
public import Gacs.Paper.Gap15.Quiet
public import Gacs.Paper.S20.Cluster

/-! Cleanness of the strips of a base z inside the body of a guarded upper site x.
The wide guard forbids upper marks only. Lower damage is still possible in the strip, as islands. So `Clean` does NOT
follow from the guard alone. What follows: all lower hits near one base, at the active dates of the guard, lie within
fifteen lower dwells of one date τ (`Twenty.grouped`). Every strip which avoids that date is clean.
Margins. Space: pitches -2 … Q+1 of z and six more pitches on each side, i.e. sites z-8B … z+next.B+7B. For
|z-x| < next.B they lie in the wide interval of x. Time: from 9 lower dwells before the first date of the strip to 3
after its last date. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {x z w : ℤ} {a : Time} {a₀ N : ℕ}

/-- The sites which the tests of a strip of z read. -/
def box (j : Stage p d) (z w : ℤ) : Prop := z-8*(j.s.B:ℤ) ≤ w ∧ w ≤ z+(j.s.next.B:ℤ)+7*(j.s.B:ℤ)

/-- **A strip without lower damage is clean.** -/
theorem clean_of_dry (fund : funded j.s) (warm : 6*highN j.s ≤ a₀)
    (dry : ∀ w, box j z w → ∀ t : Time, date a₀ 0 < t+9*j.s.high → t ≤ date a₀ N+3*j.s.high → j.h w t ∉ j.L.L.bad) :
    Clean j z a₀ N := by
  have H0 : 0 < j.s.high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have B0 : (0:ℤ) ≤ j.s.B := by positivity
  have six : 6*j.s.high ≤ date a₀ 0 := by
    unfold date
    rw [← high_cast]
    exact_mod_cast (show 6*highN j.s ≤ a₀+0 by omega)
  have four : 4*j.s.high ≤ date a₀ 0 := (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans six
  obtain ⟨A,hA⟩ : ∃ A : Time, A+4*j.s.high = date a₀ 0 := ⟨date a₀ 0-4*j.s.high,tsub_add_cancel_of_le four⟩
  refine ⟨fund,warm,fun k k0 kQ v l h => ?_⟩
  have lo : -2*(j.s.B:ℤ) ≤ k*(j.s.B:ℤ) := mul_le_mul_of_nonneg_right k0 B0
  have hi : k*(j.s.B:ℤ) ≤ (j.s.next.B:ℤ)+j.s.B := by
    have := mul_le_mul_of_nonneg_right kQ B0
    rw [(limits j.s).1]
    push_cast
    linarith
  refine Stage.quiet_test j (y := pt j z k) (a := A) (b := date a₀ N) (fun w m t f g => ?_) ?_ (by simp) ?_ h
  · refine dry w ?_ t ?_ g
    · unfold pt at m
      rw [abs_le] at m
      unfold box
      constructor <;> linarith [m.1,m.2]
    · rw [← hA]
      rify at f ⊢
      linarith
  · rify at hA six ⊢
    linarith
  · rify at hA l H0 ⊢
    linarith

end
end Gacs.Paper.SteadyBirth
