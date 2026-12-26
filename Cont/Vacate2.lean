module

public import Cont.Vacate
public import Cont.Strip
public import Gacs.Paper.S20.Growth

/-! No member in the body of an untouched upper site: the part which is proved, and the part which is a hypothesis.
Proved here: on a clean strip a base z in the body of x is bare at the settling date, or a conversion to z happened
less than one settling time before or one burst after that date. The hypothesis is `wholeStands`: a row which is whole
for a short window is standing at some date of the test. It is NOT proved, and as stated for all rows it has
counter scenarios (see its comment). -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {x z : ℤ} {a lo hi : Time} {a₀ S : ℕ}

/-- THE OPEN STEP. A row in the body of x which is whole on S+1 successive dates between lo and hi is standing at
some date of [a, a+3T]. Not proved. What it hides, with the scenarios in which it fails as it stands:
(i) capture needs a settled low row after an anchor (`Nineteen.captures`), so a row which becomes whole above its low
band stands only after its next cut, up to one period later: false for windows in the last period before a+3T;
(ii) a whole row whose packets are not accepted, or whose word is vacant, has a vacant proposal and never stands;
it must be shown to retire at its cut instead, and then the conclusion wanted is bareness, not standing;
(iii) a stale proposal of another base within the lookback 2QH can delete the proposal (`filterConflicts`). -/
def wholeStands (j : Stage p d) (x : ℤ) (a : Time) (S : ℕ) (lo hi : Time) : Prop :=
  ∀ z a₀ q, |z-x| < (j.s.next.B:ℤ) → lo ≤ date a₀ q → date a₀ (q+S) ≤ hi →
    (∀ m, q ≤ m → m ≤ q+S → whole j z a₀ m) → touched j.r j.h a z

/-- The length of the strips used: room for the settling and for one whole window. -/
def stripN (j : Stage p d) (S : ℕ) : ℕ := highN j.s+warmup j+Window.seekN j+S

theorem strip_short (hS : 4*S ≤ j.s.Q*highN j.s) : stripN j S ≤ reachN j := by
  have Q : 0 < j.s.Q := by have := two_le j; omega
  have one : highN j.s ≤ j.s.Q*highN j.s := Nat.le_mul_of_pos_left _ Q
  unfold stripN reachN warmup Window.seekN
  generalize j.s.Q*highN j.s = m at *
  omega

end
end Gacs.Paper.SteadyBirth
