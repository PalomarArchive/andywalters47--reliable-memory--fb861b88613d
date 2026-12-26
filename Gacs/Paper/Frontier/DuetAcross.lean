module

public import Gacs.Paper.Frontier.DuetAcrossBond

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Gap15
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1500000
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k n l : ℕ} {a b c t v u : Time}

theorem Carriage.through (cs : Caller.Clip j x a b c l)
    (span : c ≤ splitEnd j.s b) (ct : c ≤ t) (cost : byTime j.s c t n)
    (bound : n ≤ 108) (mid : inside j.s i (m+n)) (quiet : j.cleanStrip x i (m+n) a t) :
    j.Carriage x a b i m t := by
  induction n generalizing m t with
  | zero =>
    simp only [byTime,Nat.cast_zero,zero_mul,add_zero] at cost
    obtain rfl := le_antisymm ct cost
    refine ⟨?_,?_⟩
    · intro w d
      have row : Nineteen.cohort j.r j.h x w := by
        rcases le_total w b with early|late
        · exact (cs.start.rows w ⟨d.1,early⟩).cohort
        exact (cs.alive w ⟨late,d.2⟩).1
      exact ⟨fun k h => (row.2 k (Nat.lt_of_succ_lt (around.inner mid h).2)).2,
        fun k _ h => row.1.1.2 k (Nat.lt_of_succ_lt (around.inner mid h).2)⟩
    exact fun w d k h => (cs.alive w d).2 k (Nat.lt_of_succ_lt (around.inner mid h).2)
  | succ n ih =>
    rw [show m+n.succ=m+1+n by omega] at mid quiet
    let v := c+n*(j.s.low/4)
    rcases le_or_gt t v with tv|vt
    · exact (ih ct tv (by omega) mid quiet).shrink (Nat.le_succ _)
    have old := ih (t:=v) le_self_add le_rfl (by omega) mid (quiet.sub le_rfl le_rfl vt.le)
    have enough : byTime j.s c v 108 := by
      unfold v byTime
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.le_of_succ_le bound) zero_le)
    unfold byTime at cost
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at cost
    exact old.widenTime cs span le_self_add enough (mid.smaller (Nat.le_add_right _ _))
      (quiet.sub (Nat.le_add_right _ _) le_rfl le_rfl) vt cost

theorem crossGoal : CrossGoal := by
  intro p d j x i l a b c t cs short ct time mid quiet
  exact Carriage.through cs short ct time le_rfl mid quiet

#print axioms crossGoal

end
end Gacs.Paper.Frontier.Stage

