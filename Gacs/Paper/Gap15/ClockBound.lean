module

public import Gacs.Paper.Gap15.ClockBlame

/-! G · §16.4 → §20.2. A warm row, early interior clock, no initial age-zero extension and one live interval per arm position suffice for the whole clean-strip budget. The pulse and terminal windows may overlap. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {i : ℕ}

theorem pay_disturbances (dry : j.clearBand o a b) (keep : j.armRun o a b) :
    ∃ dates : Finset Time, dates.card ≤ 12*j.s.Q+1 ∧
      ∀ w v : Time, a ≤ v → v ≤ b → w ≤ v → v ≤ w+j.s.high → j.disturbance o a b w v →
      ∃ u ∈ dates, u ≤ v ∧ v < u+2820*j.s.high := by
  obtain ⟨starts,s₁,at₁⟩ := j.covers_arms keep
  obtain ⟨ends,s₂,at₂⟩ := j.cover_peaks dry keep
  refine ⟨insert a (starts ∪ ends),?_,?_⟩
  · have n := Finset.card_union_le starts ends
    have m := Finset.card_insert_le a (starts ∪ ends)
    omega
  intro w v late hi before lag paid
  rcases paid with first|⟨m,u,lo,uv,born,tail⟩|⟨m,peak⟩
  · exact ⟨a,Finset.mem_insert_self _ _,late,first⟩
  · exact ⟨u,Finset.mem_insert_of_mem (Finset.mem_union_left _ (at₁ m u lo
      (uv.trans hi) born)),uv,tail⟩
  obtain ⟨u,hu,uw,early⟩ := at₂ m w peak
  refine ⟨u,Finset.mem_insert_of_mem (Finset.mem_union_right _ hu),uw.trans before,?_⟩
  apply (lag.trans_lt (add_lt_add_left early j.s.high)).trans_le
  rw [show u+534*j.s.high+j.s.high = u+535*j.s.high by ring]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

theorem strip_bound (room : 400000000 ≤ j.s.plan.R) (inner : 0 < i ∧ i+1 < j.s.Q)
    (dry : j.clearBand o a b) (safe : j.pitchGuard o a b)
    (warm : j.warmRow o a b) (low : ∀ u ∈ Set.Ico a b, j.belowAt o i u)
    (init : j.armStart o (a+2*j.s.high)) (keep : j.armRun o a b) :
    j.affordable o a b := by
  obtain ⟨dates,size,cover⟩ := j.pay_disturbances dry keep
  refine ⟨_,?_,j.pulse_fit dates size room⟩
  intro x v deep hi sw now soft w stamp next bad
  obtain ⟨nc,past,paid⟩ := j.exceptional (Gap15.affordable room) inner dry safe warm low init
    deep hi sw now soft stamp next bad
  have lag := (j.late_prior dry deep hi now next).2.1
  obtain ⟨q,g,l,h⟩ := cover w v (le_self_add.trans (lt_of_not_ge deep).le) hi next.1.le lag paid
  exact ⟨nc,past,j.pulse_slot g l h⟩

end Stage

end
end Gacs.Paper.Frontier
