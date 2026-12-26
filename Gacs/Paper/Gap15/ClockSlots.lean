module

public import Gacs.Paper.Gap15.ClockCommit

/-! G · §16.4 → §20.2. An arbitrary number of exceptional physical calls in a common interval shorter than the minimum observation lag can cost only one debit along any route. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ}

def credit (dates : Finset Time) (v : Time) :=
  initialFee + jumpFee * (dates.filter (· ≤ v)).card

theorem credit_bounds (dates : Finset Time) (v : Time) :
    initialFee ≤ credit dates v ∧ credit dates v ≤ initialFee + jumpFee * dates.card :=
  ⟨Nat.le_add_right _ _,Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Finset.card_filter_le _ _)) _⟩

theorem credit_order (dates : Finset Time) : Monotone (credit dates) := by
  intro x y le
  refine Nat.add_le_add_left (Nat.mul_le_mul_left _ (Finset.card_le_card ?_)) _
  intro i bound
  obtain ⟨mem,lo⟩ := Finset.mem_filter.mp bound
  exact Finset.mem_filter.mpr ⟨mem,lo.trans le⟩

theorem credit_raise {dates : Finset Time}
    (p : t ∈ dates) (lo : u < t) (hi : t ≤ v) :
    credit dates u + jumpFee ≤ credit dates v := by
  have lt : dates.filter (· ≤ u) ⊂ dates.filter (· ≤ v) := by
    refine ⟨?_,fun h => lo.not_ge (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨p,hi⟩))).2⟩
    intro i bound
    obtain ⟨m,e⟩ := Finset.mem_filter.mp bound
    exact Finset.mem_filter.mpr ⟨m,e.trans (lo.le.trans hi)⟩
  have le := Nat.mul_le_mul_left jumpFee (Finset.card_lt_card lt)
  rw [Nat.mul_succ] at le
  unfold credit
  omega

/-- All committed calls with a non-ordinary predecessor are
placed in a union of windows of width L/4. The right end of
each window is open. Multiple calls at different sites can
share a date, even if the lower schedule is asynchronous. -/
def slotted (o : ℤ) (a b : Time) (dates : Finset Time) :=
  ∀ x t, ¬ j.fresh a t → t ≤ b → switch j.h x t → resident j.r j.h o ⟨x,t⟩ → calm (headAt j.r j.h ⟨x,t⟩) →
    ∀ w, switch j.h x w → Seven.nextSwitch j.h x w t →
      ¬ j.ordinary x w t →
      ¬ j.crosses x w t ∧ j.tame x w t ∧ ∃ q ∈ dates, q ≤ t ∧ t < q+j.M.P.lower/4

theorem fund_slots {dates : Finset Time} (on : j.slotted o a b dates) :
    j.budgeted o a b (credit dates) := by
  intro x v deep hi sw now soft w st next
  by_cases occ : j.ordinary x w v
  · exact .inl occ
  obtain ⟨direct,past,q,mem,start,stop⟩ := on x v deep hi sw now soft w st next occ
  exact .inr ⟨direct,past,fun _ lag => credit_raise mem
    (lt_of_add_lt_add_right (lag.trans_lt stop)) start⟩

end Stage

end
end Gacs.Paper.Frontier
