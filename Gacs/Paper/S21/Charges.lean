module

public import Gacs.Paper.S21.Clear

/-! Consumer B. Each side of the
terminal rectangle and each side of an
interlevel transfer fits a fixed multiple
of Q U′. The linear factor in the proof is
deliberately common to all observations. -/

@[expose] public section

namespace Gacs.Paper.SelfOrg

open MeasureTheory Eleven
open scoped Classical ENNReal
noncomputable section

variable (f : Layout) (n : ℕ)

/-- Six read intervals per upper period, each with up to two adjacent
sources, plus the existing margins. The probability allowance is unchanged. -/
def wide := 12*(C₂+stay)*hiFactor f.R n+(girth+9)
def back := (C₂+stay)*hiFactor f.R n+Twelve.span₀+11
def lag := (stay+Twelve.span₀+24)*hiFactor f.R n
def allowanceSide := 1000000 * (Q f.R n * U f.R n)

/-- The common bound on sides includes
the exact physical ratio, the previous
color history, and a cover by adjacent
body intervals with overlap. -/
theorem sizes :
    1 ≤ allowanceSide f n ∧
    2*wide f n+1 ≤ allowanceSide f n ∧ back f n ≤ allowanceSide f n ∧
    (2*girth+1)*Q f.R n ≤ allowanceSide f n ∧ lag f n ≤ allowanceSide f n ∧
    3*C₁*Q f.R n ≤ allowanceSide f n ∧
    C₂*hiFactor f.R n ≤ allowanceSide f n := by
  have q := (base_factors f.large n).1
  have w := f.large
  have t := large_factors f.large n
  have a := Nat.le_mul_of_pos_right (Q f.R n) (show 0 < U f.R n by omega)
  have b := Nat.le_mul_of_pos_left (U f.R n) (show 0 < Q f.R n by omega)
  norm_num [allowanceSide,wide,back,lag,girth,stay,C₁,C₂,Twelve.span₀]
  omega

/-- Every such product of two side
counts is no larger than the allowance
in the time-power proof. -/
theorem funded_box {X Y : ℕ}
    (x : X ≤ allowanceSide f n) (y : Y ≤ allowanceSide f n) :
    (↑(X*Y:ℕ):ℝ) ≤ toll f n := by
  apply le_trans (Nat.cast_le.mpr (Nat.mul_le_mul x y))
  unfold allowanceSide toll area cost
  push_cast
  exact le_of_eq (by ring)

/-- This same bound pays for the
number of initial color checks on the
terminal strip. -/
theorem funded_cover : (↑(2*wide f n+1:ℕ):ℝ) ≤ toll f n := by
  have h := sizes f n
  simpa using funded_box f n h.2.1 h.1

/-- A single bottom read and all
other single restoration tests fit. -/
theorem funded_read : 1 ≤ toll f n := by
  have h := (sizes f n).1
  simpa using funded_box f n h h

end
end Gacs.Paper.SelfOrg
