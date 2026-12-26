module

public import Gacs.Paper.S17.Locate

/-! Lemma 17.2(4). Real frozen marks from the neighbourhood
projections and physical dwell checks. Use the two exposed
members at the fracture as sources. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Rob)
variable {s : Level} {S D : Type} {M : Rob S D} {h : History ℤ S}
    {j k : Bool} {a t : Time} {v w : Beam s} {d : ℕ}

/-- Waiting for all possible initially stale directed marks and
for the new tip signal costs at most 2772 upper periods. -/
theorem settle_bound (M : Rob S D) (a : Time) (i : ℕ) (b : i < delta) :
    reaches M a i ≤ a+2772*M.P.upper := by
  have g : (i:Time)+1 ≤ 21 := by
    have l : i+1 ≤ 21 := b
    exact_mod_cast l
  calc
    _ ≤ sweepTime M a delta + 21*(2*M.P.upper) :=
      add_le_add_right (mul_le_mul_of_nonneg_right g zero_le) _
    _ = a+2772*M.P.upper := by norm_num [sweepTime,tau,coolTime,delta]; ring
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

structure Received (v : Beam s) (i : ℕ) where
  M : Rob S D
  h : History ℤ S
  a : Time
  t : Time
  ray : Patch s M h v.toward v.rise a t
  steady : Front ray v.d
  delayed : a+2772*M.P.upper ≤ t
  same : ∀ r, r ≤ v.d → v.cell i r = ray.f.value (h (ray.place r) t)

/-- Every old label on the shoulder is frozen with the right
polarity. The result allows arbitrary initial mark fields. -/
theorem marks_read {i : ℕ} (q : Received (S := S) (D := D) v i) : marked v i := by
  intro r b
  have y := arrival q.steady r b q.t ((settle_bound q.M q.a r
    (b.trans_lt q.steady.width)).trans q.delayed) le_rfl
  rw [q.same r b]
  exact y.1

/-- The settled bound and the two-visits correction both fit
before the fresh 14.22 timeout. This includes Δ serial
Purge deadlines, Δ preliminary depth calls, one 264-call live
obstacle and a 132-call revival. Allow four upper periods per
pair of visits once Freeze and the supporting links settle. -/
theorem seal_budget (s : Level) :
    (21*265 + 21 + 264 + 132 + 2772 + 2*20*4 : Time)*s.high ≤ 13500*s.low := by
  calc
    _ ≤ (4457:Time)*(3*s.low) := by
      have h := mul_le_mul_of_nonneg_left (limits s).2.2.2.2
        (show (0:Time) ≤ 4457 by positivity)
      convert h using 1; ring
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) zero_le

end
end Gacs.Paper.Seventeen
