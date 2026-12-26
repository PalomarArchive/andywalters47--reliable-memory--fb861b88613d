module

public import Cont.Vacate
public import Cont.Struck2

/-! **The sites far from a hit are clean through the hit.** First part of the crossing of a hit: the local site conditions.

`Twenty.grouped` puts all lower damage near one base within 15 pitches of one site w₀ (and within 15 dwells of one date τ).
`strips_clean` (`Mine.Vacate`) uses the dates only. Here the pitches are used too:

* `site_of_dry`: the conditions `Site` of ONE pitch y (tests and guards of y and of its two neighbours, the only facts of a
  `Window` which the one-pitch lemmas `Site.follows`, `Site.fate`, `Site.spaced`, ... read) follow from the absence of lower
  damage in the box of 7 pitches around y, from 9 dwells before the first date to 3 after the last.
* `sites_far`: there are a site w₀ and a date τ such that every pitch y of the strip of z at 21 pitches or more from w₀ is a
  `Site` on every window, also on one which contains τ; and every pitch is a `Site` on a window which avoids τ.

Not proved here: that a member of such a pitch keeps its links across τ (that needs the member lemmas of `Window`, which
ask `graft` and `pure` besides the tests; see the report). -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {x y z : ℤ} {a : Time} {a₀ N : ℕ}

/-- **A pitch without lower damage around it is a clean site.** -/
theorem site_of_dry (fund : funded j.s) (warm : 6*highN j.s ≤ a₀)
    (dry : ∀ w, |w-y| ≤ 7*(j.s.B:ℤ) → ∀ t : Time, date a₀ 0 < t+9*j.s.high → t ≤ date a₀ N+3*j.s.high →
      j.h w t ∉ j.L.L.bad) : Site j y a₀ N := by
  have H0 : 0 < j.s.high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have six : 6*j.s.high ≤ date a₀ 0 := by
    unfold date
    rw [← high_cast]
    exact_mod_cast (show 6*highN j.s ≤ a₀+0 by omega)
  have four : 4*j.s.high ≤ date a₀ 0 := (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans six
  obtain ⟨A,hA⟩ : ∃ A : Time, A+4*j.s.high = date a₀ 0 := ⟨date a₀ 0-4*j.s.high,tsub_add_cancel_of_le four⟩
  refine ⟨fund,warm,fun y' hy v l h => ?_⟩
  have yx : -(j.s.B:ℤ) ≤ y'-y ∧ y'-y ≤ (j.s.B:ℤ) := by
    rcases hy with rfl|⟨i,rfl⟩
    · omega
    · cases i <;> simp [Gap15.near,Ten.shift,show j.A.M.B = j.s.B from rfl]
  refine Stage.quiet_test j (y := y') (a := A) (b := date a₀ N) (fun w m t f g => ?_) ?_ (by simp) ?_ h
  · refine dry w ?_ t ?_ g
    · rw [abs_le] at m ⊢
      omega
    · rw [← hA]
      rify at f ⊢
      linarith
  · rify at hA six ⊢
    linarith
  · rify at hA l H0 ⊢
    linarith

end
end Gacs.Paper.SteadyBirth
