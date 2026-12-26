module

public import Gacs.Paper.Gap15.ClockZeroEnd

/-! G · §16.4 → §20.2. The original RQ/5 allowance pays both arms' initial zero-age sweep and the startup collar. The first part of the interval is paid directly, without a starting assumption on the external tracks. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time} {i : ℕ}

theorem sweep_cost (s : Level) : 810*s.Q+2953 ≤ stripBudget s := by
  have r : 9^3*(9+1) ≤ s.plan.R :=
    (Nat.mul_le_mul (Nat.pow_le_pow_left s.plan.wide _)
      (Nat.add_le_add_right s.plan.wide _)).trans s.plan.ample
  have := Nat.mul_le_mul_right s.Q r
  have size := (stages s).1
  unfold stripBudget
  norm_num at *
  omega

theorem paid_entry (o : ℤ) (a b : Time) (k : ℕ) :
    EarlyStrip.first j o (paidPitch j.s a j.s.Q) b a k (stripBudget j.s) := by
  intro x v _ start _ _
  apply reserved_start
  have q : (810*j.s.Q+2820)+j.calls x v ≤ stripBudget j.s := by
    have upper : j.calls x v ≤ 133 := (march_range _).2
    have := sweep_cost j.s
    omega
  have z := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr q) (zero_le : (0:Time) ≤ j.s.high)
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_ofNat,add_mul,add_mul] at z
  exact (add_le_add_left start _).trans (by
    unfold EarlyStrip.margin paidPitch
    rw [add_assoc,add_assoc]
    rw [add_assoc] at z
    exact add_le_add_right z _)

theorem sweep_ready (f : Gap15.funded j.s) (inside : 0 < i ∧ i+1 < j.s.Q)
    (dry : j.clearBand o a b) (safe : j.pitchGuard o a b)
    (warm : j.warmRow o a b) (low : ∀ t ∈ Set.Ico a b, j.belowAt o i t)
    (ready : paidPitch j.s a j.s.Q+2*j.s.high ≤ b) :
    j.EarlyStrip o (paidPitch j.s a j.s.Q) b i := by
  have h : a ≤ paidPitch j.s a j.s.Q := le_self_add
  refine ⟨f,inside,fun z r t l u => dry z r t (h.trans_lt l) u,
    fun k q t l => safe k q t ⟨h.trans l.1,l.2⟩,
    fun t l _ => j.whole_until f inside warm safe low ⟨h.trans l.1,l.2⟩,
    fun t l => low t ⟨h.trans l.1,l.2⟩,j.zero_clear f dry ?_ ready⟩
  unfold paidPitch
  rw [add_right_comm]

theorem sweep_timed (f : Gap15.funded j.s) (inside : 0 < i ∧ i+1 < j.s.Q)
    (dry : j.clearBand o a b) (safe : j.pitchGuard o a b)
    (warm : j.warmRow o a b) (low : ∀ t ∈ Set.Ico a b, j.belowAt o i t)
    (hi : v ≤ b) (now : j.beforeCut o x v) :
    Timed j.r j.h a ⟨x,v⟩ k (stripBudget j.s) := by
  by_cases small : v ≤ paidPitch j.s a j.s.Q + 2*j.s.high
  · refine ⟨_,le_rfl,.base _ _ _ (small.trans ?_)⟩
    unfold paidPitch
    rw [add_assoc,← add_mul]
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_right _ zero_le
    have := sweep_cost j.s
    exact_mod_cast (show 810*j.s.Q+2 ≤ stripBudget j.s by omega)
  have lo := le_of_not_ge small
  exact (j.sweep_ready f inside dry safe warm low (lo.trans hi)).run
    (j.paid_entry o a b k) (le_self_add.trans lo) hi now


end Stage

end
end Gacs.Paper.Frontier
