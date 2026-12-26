module

public import Gacs.Paper.S15.Count

/-! For the actual levels, the hypotheses
used on p.154 imply the strict time
restriction in L15.8. λ = 3/2.
Use U′ = p₁U and the lower multiplier
U′−RQ, without identifying these periods. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable (s : Level) {k L : ℕ}

/-- Even six times L times the full
p₂+1 is less than the actual lower
period multiplier in the assumed range. -/
theorem quarter_factor (h : 2*k+9*L*p₂ < 2*s.U) :
    6*L*(p₂+1) < Eleven.loFactor s.plan.R s.n := by
  have c := (Eleven.period_factors s.plan.large s.n).1
  rw [Twelve.elapsed s] at c
  have d : s.plan.R * s.Q ≤ s.U := by
    have y := (Eleven.lengths s.plan (s.n+1)).2.2.1
    have f : s.plan.R ≤ s.plan.R*s.next.P := Nat.le_mul_of_pos_right _ y
    have v := Nat.mul_le_mul_right s.Q f
    unfold Level.U Level.stop Level.growing
    omega
  change Eleven.loFactor s.plan.R s.n + s.plan.R*s.Q = p₁*s.U at c
  norm_num [p₂,p₁,p₀,healSpan,delta] at h c ⊢
  omega

/-- At any such earlier endpoint, (e)
really does allow application of the time
hypothesis of L15.8, if a trace-back
path to the endpoint has been obtained. -/
theorem quarter_time (h : 2*k+9*L*p₂ < 2*s.U) :
    4*(L*tau p₂ s.high) < s.next.low := by
  obtain ⟨_,_,p,_,d⟩ := limits s
  have e : ((6*L*(p₂+1):ℕ):Time) < (Eleven.loFactor s.plan.R s.n:Time) :=
    Nat.cast_lt.mpr (quarter_factor s h)
  calc
    _ = 2*(L:Time)*(p₂+1:Time)*(2*s.high) := by unfold tau; ring
    _ ≤ 2*(L:Time)*(p₂+1:Time)*(3*s.low) := mul_le_mul_of_nonneg_left d zero_le
    _ = s.low*((6*L*(p₂+1):ℕ):Time) := by push_cast; ring
    _ < s.low*(Eleven.loFactor s.plan.R s.n:Time) := mul_lt_mul_of_pos_left e p
    _ = s.next.low := by
      change (_:Time)*_ = (Eleven.lower s.plan.R (s.n+1):Time)
      rw [Eleven.lower,Nat.cast_mul]
      rfl

/-- The estimate is inherited by any
segment lying between the start and end
of P₁, including the P₂ interval in step 1.1. -/
theorem quarter_segment (h : 2*k+9*L*p₂ < 2*s.U) {x y p q : Time}
    (e : y ≤ x+L*tau p₂ s.high) (l : x ≤ p) (r : q ≤ y) :
    4*(q-p) < s.next.low := by
  have u : q-p ≤ L*tau p₂ s.high := tsub_le_iff_left.mpr
    ((r.trans e).trans (add_le_add_left l _))
  exact (mul_le_mul_of_nonneg_left u zero_le).trans_lt (quarter_time s h)

end
end Gacs.Paper.Fifteen
