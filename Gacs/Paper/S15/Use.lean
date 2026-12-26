module

public import Gacs.Paper.S15.Quarter

/-! Page 154, step 1.1. Distinguish the
bound needed from the printed p₁ comparison
and state exactly how the stronger one would
follow from the age estimate in 15.8(c). -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {p q : Event} {ps : List Event} {L : ℕ}

/-- If all links cost one age unit or
less, a path originating with age zero
cannot reach the forbidden threshold.
Only the p₂ count is needed here. -/
theorem zero_count (h : TraceBudget A p ps q) (f : Chain (charged A) p ps q)
    (ratio : 2*A.M.P.upper ≤ 3*A.M.P.lower)
    (w : q.t ≤ p.t + L*tau p₂ A.M.P.upper) (a : 0 < L)
    (i : (ageAt A q).val ≤ ps.length) :
    2*(ageAt A q).val < 9*L*p₂ := by
  exact (Nat.mul_le_mul_left _ i).trans_lt (count_strict A h f ratio w a)

/-- The apparently smaller p₁ figure on
p.154 follows arithmetically if the bound
of 15.8(c) holds and the endpoint age is
the progress from zero. The second premise
must not be inferred across arbitrary cuts. -/
theorem small_comparison (h : TraceBudget A p ps q) (f : Chain (charged A) p ps q)
    (ratio : 2*A.M.P.upper ≤ 3*A.M.P.lower)
    (w : q.t ≤ p.t + L*tau p₂ A.M.P.upper) (a : 0 < L)
    (e : (p₁:ℤ)*ageProgress A p ps ≤ (ps.length:ℤ)+p₁*(delta+2:ℤ))
    (r : (ageAt A q).val = ageProgress A p ps) :
    2*(ageAt A q).val < 9*L*p₁ := by
  have k := count_strict A h f ratio w a
  norm_num [p₂,p₁,p₀,delta,healSpan] at e k ⊢
  omega

/-- On the interval of P₂ the time
restriction of 15.8 and the asserted
length estimate both follow under the
listed charges. No age comparison, spatial
bound or permission to splice is presumed. -/
theorem step_e {x y : Time} {k : ℕ} (i : 2*k+9*L*p₂ < 2*s.U)
    (e : y ≤ x+L*tau p₂ s.high) (l : x ≤ p.t) (r : q.t ≤ y)
    (b : A.M.P.lower = s.low) (t : A.M.P.upper = s.high)
    (h : TraceBudget A p ps q) (f : Chain (charged A) p ps q) (a : 0 < L) :
    4*(q.t-p.t) < s.next.low ∧ 2*ps.length < 9*L*p₂ := by
  refine ⟨quarter_segment s i e l r,count_strict A h f ?_ ?_ a⟩
  · rw [b,t]
    exact (limits s).2.2.2.2
  rw [t]
  exact (r.trans e).trans (add_le_add_left l _)

end
end Gacs.Paper.Fifteen
