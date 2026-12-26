module

public import Gacs.Paper.S15.Window

/-! Lemma 15.12 step 1.1 applies the count
from 15.8(b). No bound on colonies or age
is assumed for this arithmetic. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {p q : Event} {ps : List Event} {L : ℕ}

/-- Under the stated duration estimate
the link count costs at most Δ+1 plus
three times L times (p₂+1), using the
discrete construction's λ = 3/2. -/
theorem count_links (h : TraceBudget A p ps q) (f : Chain (charged A) p ps q)
    (ratio : 2*A.M.P.upper ≤ 3*A.M.P.lower)
    (w : q.t ≤ p.t + L*tau p₂ A.M.P.upper) :
    ps.length ≤ delta+1 + 3*L*(p₂+1) := by
  have u := le_of_add_le_add_left ((half_time A h f).trans w)
  let m := ps.length-(delta+1)
  have t : (m:Time)*A.M.P.lower ≤ ((3*L*(p₂+1):ℕ):Time)*A.M.P.lower := by
    calc
      _ = 2*((m:Time)*(A.M.P.lower/2)) := by ring
      _ ≤ 2*(L*tau p₂ A.M.P.upper) := mul_le_mul_of_nonneg_left u zero_le
      _ = (L:Time)*(p₂+1:Time)*(2*A.M.P.upper) := by unfold tau; ring
      _ ≤ (L:Time)*(p₂+1:Time)*(3*A.M.P.lower) := mul_le_mul_of_nonneg_left ratio zero_le
      _ = _ := by push_cast; ring
  have a : m ≤ 3*L*(p₂+1) :=
    Nat.cast_le.mp (le_of_mul_le_mul_right t A.M.P.pos)
  unfold m at a
  omega

/-- The count is strictly below the
printed 3Lλp₂, retaining both the plus one
in τ₂ and the extra exceptional link, even
when L is only one. -/
theorem count_strict (h : TraceBudget A p ps q) (f : Chain (charged A) p ps q)
    (ratio : 2*A.M.P.upper ≤ 3*A.M.P.lower)
    (w : q.t ≤ p.t + L*tau p₂ A.M.P.upper) (a : 0 < L) :
    2*ps.length < 9*L*p₂ := by
  have k := count_links A h f ratio w
  norm_num [p₂,p₀,delta,healSpan] at k ⊢
  omega

end
end Gacs.Paper.Fifteen
