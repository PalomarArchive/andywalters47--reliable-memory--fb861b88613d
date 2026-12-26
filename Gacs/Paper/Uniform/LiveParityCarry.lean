module

public import Gacs.Paper.Uniform.LiveParitySweep

/-! §19.1. A full scan round shifts one column. The companion
register independently follows its selected accumulation rule. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}


variable {x : Trace} {N src : ℕ} {dir : Bool} {a : Choice}

theorem tap_use (x : Plane) (i : ℕ) (old : Bool) (a : Mode) :
    actBit (source x i) old (tap a) = a.use (x i result) (x i carrier) := by
  cases a <;> rfl

variable (p : Sweeps N src dir a x t)
include p

theorem shift (h : i < N) (u : r < N) :
    x (beat t (r+1)) i carrier =
      actBit (source (x (beat t r)) i) (x (beat t r) i transit) (pull N dir i) := by
  have a := segment p h u 0 (by decide) transit (by decide)
  have b := segment p h u 1 (by decide) transit (by decide)
  have c := segment p h u 2 (by decide) transit (by decide)
  have e := segment p h u 3 (by decide) carrier (by decide)
  simp only [show (1:ℕ) ≠ 0 by decide, show (2:ℕ) ≠ 0 by decide,
    show (2:ℕ) ≠ 1 by decide, show (3:ℕ) ≠ 0 by decide,
    show (3:ℕ) ≠ 1 by decide, show (3:ℕ) ≠ 2 by decide,
    ite_false,ite_true,written,other _ (show transit ≠ result by decide),
    other _ (show transit ≠ shadow by decide),actBit,source] at a b c e
  rw [beat_next]
  exact e.trans (c.trans (b.trans a))

theorem take_step (h : i < N) (u : r < N) :
    x (beat t (r+1)) i result =
      (a r i).use (x (beat t r) i result) (x (beat t r) i carrier) := by
  have ar := segment p h u 0 (by decide) result (by decide)
  have ac := segment p h u 0 (by decide) carrier (by decide)
  have b := segment p h u 1 (by decide) shadow (by decide)
  have c := segment p h u 2 (by decide) result (by decide)
  have e := segment p h u 3 (by decide) result (by decide)
  simp only [show (2:ℕ) ≠ 0 by decide,
    show (2:ℕ) ≠ 1 by decide, show (3:ℕ) ≠ 0 by decide,
    show (3:ℕ) ≠ 1 by decide, show (3:ℕ) ≠ 2 by decide,
    ite_false,ite_true,written,other _ (show result ≠ carrier by decide),
    other _ (show result ≠ transit by decide),other _ (show carrier ≠ transit by decide),
    actBit,source] at ar ac c e
  rw [ite_eq_right (by decide),ite_eq_left rfl,written,tap_use,ar,ac] at b
  rw [beat_next]
  exact e.trans (c.trans b)


end
end Gacs.Paper.Uniform.Live.Parity

