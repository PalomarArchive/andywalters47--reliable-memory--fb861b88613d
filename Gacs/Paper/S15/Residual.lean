module

public import Gacs.Paper.S15.FirstCut

/-! L15.12 pp.154 and 158. Use the
time-dependent upper bound of part 4
when entering a gap, so that age already
spent and travel remaining are charged
against a single interval. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {p q : Event} {ps : List Event} {L k : ℕ} {x : Time}

def rightAgeAt (x : Time) (k : ℕ) (p : Event) :=
  2*x+(atCell A p).age.val*A.M.P.lower ≤
    2*p.t+(k+1:Time)*A.M.P.lower

/-- In the gap-age calculation, charge
only the links after the actual entry.
Combining the prior age with these links
cancels the entry date on the two sides. -/
theorem cancel_entry (age : rightAgeAt A x k p) (h : TraceBudget A p ps q)
    (f : Chain (charged A) p ps q) :
    2*x+(((atCell A p).age.val+ps.length:ℕ):Time)*A.M.P.lower ≤
      2*q.t+(k+delta+2:Time)*A.M.P.lower := by
  let m := ps.length-(delta+1)
  have k' : ps.length ≤ m+delta+1 := by unfold m; omega
  have v : (ps.length:Time) ≤ (m:Time)+delta+1 := by exact_mod_cast k'
  have e := mul_le_mul_of_nonneg_left (half_time A h f) (show (0:Time) ≤ 2 from zero_le)
  let l := A.M.P.lower
  let a := (atCell A p).age.val
  calc
    _ = 2*x + (a:Time)*l + ps.length*l := by unfold a l; push_cast; ring
    _ ≤ 2*p.t+(k+1:Time)*l + ((m:Time)+delta+1)*l :=
      add_le_add age (mul_le_mul_of_nonneg_right v zero_le)
    _ = 2*(p.t+(m:Time)*(l/2))+(k+delta+2:Time)*l := by ring
    _ ≤ _ := add_le_add_left e _

/-- With the caller's total duration,
the attained age plus every remaining
link stays below k+3Lλp₂, not twice
that growth allowance. -/
theorem room_after (age : rightAgeAt A x k p) (h : TraceBudget A p ps q)
    (f : Chain (charged A) p ps q) (ratio : 2*A.M.P.upper ≤ 3*A.M.P.lower)
    (w : q.t ≤ x + L*tau p₂ A.M.P.upper) (a : 0 < L) :
    2*((atCell A p).age.val+ps.length) < 2*k+9*L*p₂ := by
  have e := cancel_entry A age h f
  let l := A.M.P.lower
  have t : 2*q.t+(k+delta+2:Time)*l ≤
      2*x+((k+delta+2+3*L*(p₂+1):ℕ):Time)*l := by
    calc
      _ ≤ 2*(x+L*tau p₂ A.M.P.upper)+(k+delta+2:Time)*l :=
        add_le_add_left (mul_le_mul_of_nonneg_left w zero_le) _
      _ = 2*x+(k+delta+2:Time)*l+(L:Time)*(p₂+1:Time)*(2*A.M.P.upper) := by
        unfold tau; ring
      _ ≤ 2*x+(k+delta+2:Time)*l+(L:Time)*(p₂+1:Time)*(3*l) :=
        add_le_add_right (mul_le_mul_of_nonneg_left ratio zero_le) _
      _ = _ := by push_cast; ring
  have z : (atCell A p).age.val+ps.length ≤ k+delta+2+3*L*(p₂+1) :=
    Nat.cast_le.mp (le_of_mul_le_mul_right (le_of_add_le_add_left (e.trans t)) A.M.P.pos)
  norm_num [p₂,p₀,delta,healSpan] at z ⊢
  omega

end
end Gacs.Paper.Fifteen
