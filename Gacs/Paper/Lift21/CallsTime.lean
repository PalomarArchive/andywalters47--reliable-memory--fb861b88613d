module

public import Gacs.Paper.Lift21.Displace

/-! D → 21.11. The common growth interval pays for a complete run of local displacement. -/

@[expose] public section

namespace Gacs.Paper.Lift21

open MeasureTheory Eleven
open scoped Classical ENNReal
noncomputable section

open Twelve

variable {s : Level} {L : ℕ}

/-- In the common interval reserve four upper dwells to deliver
the wish. The remaining time suffices for both phases of Die and
the single animation even with the worst initial timer. -/
theorem call_time (l : 0 < L) (q : 75*(p₂+1) ≤ s.plan.R) :
    (4+responseCalls:Time)*s.high ≤ stride s L / 64 := by
  have a : 212925 ≤ s.plan.R * L := le_trans
    (show 212925 ≤ s.plan.R from q) (Nat.le_mul_of_pos_right _ l)
  have h : (212925:Time)*s.low ≤ s.low*s.plan.R*L := by
    rw [mul_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast a) zero_le
  have g := (limits s).2.2.2.2
  have p : (0:ℝ) ≤ s.low := NNReal.coe_nonneg _
  unfold stride clockMass
  rify at g h ⊢
  norm_num [responseCalls,p₁,p₀]
  linarith only [g,h,p]

/-- The successive atomic reads fit using only the upper dwell
of each successful service call, with no alignment of the two clocks. -/
theorem read_dates (l : 0 < L) (q : 75*(p₂+1) ≤ s.plan.R) {a : Time}
    {t : ℕ → Time} (f : a ≤ t 0) (d : t 0 ≤ a+4*s.high)
    (p : ∀ k < responseCalls, t k ≤ t (k+1) ∧ t (k+1) ≤ t k+s.high) :
    ∀ k ≤ responseCalls, t k ∈ Set.Icc a (a+stride s L/64) := by
  have r : ∀ k ≤ responseCalls, a ≤ t k ∧ t k ≤ a+(4+(k:Time))*s.high := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨f,by simpa using d⟩
    | succ k ih =>
      intro i
      have v := p k i
      obtain ⟨z,g⟩ := ih (Nat.le_of_succ_le i)
      refine ⟨z.trans v.1,v.2.trans ((add_le_add_left g _).trans_eq ?_)⟩
      push_cast
      ring
  intro k i
  obtain ⟨z,g⟩ := r k i
  have e : 4+(k:Time) ≤ 4+(responseCalls:Time) := add_le_add_right (Nat.cast_le.mpr i) _
  exact ⟨z,g.trans (add_le_add_right ((mul_le_mul_of_nonneg_right e zero_le).trans
    (call_time l q)) _)⟩

end
end Gacs.Paper.Lift21
