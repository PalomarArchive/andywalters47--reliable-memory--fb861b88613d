module

public import Cut22.Result
public import Gacs.Paper.S17.TicketCover
public import Gacs.Paper.S11.Charged

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {b E : Time} {x : ℤ} {dir : Bool}

set_option maxHeartbeats 900000 in
/-- Eighteen consecutive reports with genuine intervening switches force the
link at any time from one dwell before the last read while both members stay. -/
theorem back_dates (f : funded j.s) (r : ℕ → Time) (seq : Monotone r)
    (nearby : ∀ i < 17, r (i+1) ≤ r i + 2*j.M.P.upper)
    (call : ∀ i < 17, ∃ c, r i < c ∧ c ≤ r (i+1) ∧ switch j.A.h x c)
    (hit : ∀ i < 18, j.contact x dir (r i))
    (left : MemberRun j.A x (r 0) E) (right : MemberRun j.A (near j.A x dir) (r 0) b)
    (stop : r 17 ≤ E) (be : b ≤ E) (later : r 17 ≤ b+j.M.P.upper) :
    j.contact x dir b := by
  have toll (i n : ℕ) (le : i+n < 17) :
      ∃ c, r i + (n:Time)*j.M.P.lower ≤ c ∧ c ≤ r (i+n+1) ∧ switch j.A.h x c := by
    induction n with
    | zero =>
      obtain ⟨c, a, z, w⟩ := call i le
      exact ⟨c,by simpa using a.le,z,w⟩
    | succ n ih =>
      obtain ⟨c, a, z, w⟩ := ih (by omega)
      obtain ⟨q, cut, end₁, sw⟩ := call (i+n+1) le
      have gap := left.separated_calls ((seq (show 0 ≤ i from Nat.zero_le i)).trans (le_self_add.trans a))
        (z.trans_lt cut) (end₁.trans ((seq (by omega)).trans stop)) w sw
      refine ⟨q,?_,end₁,sw⟩
      rw [Nat.cast_succ,add_mul,one_mul,←add_assoc]
      exact (add_le_add_left a _).trans gap
  have span (i n : ℕ) (le : i+n ≤ 17) :
      r (i+n) ≤ r i + (n:Time)*(2*j.M.P.upper) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,←add_assoc (r i)]
      exact (nearby (i+n) (by omega)).trans (add_le_add_left (ih (by omega)) _)
  have low (i n : ℕ) (le : i+n < 17) :
      r i + (n:Time)*j.M.P.lower ≤ r (i+n+1) := by
    obtain ⟨c,a,z,_⟩ := toll i n le
    exact a.trans z
  have rate : 3*j.M.P.upper ≤ 4*j.M.P.lower := by
    have g := j.s.plan.tight j.s.n
    have q : 3*Eleven.upper j.s.plan.R j.s.n ≤ 4*Eleven.lower j.s.plan.R j.s.n := by omega
    change 3*j.s.high ≤ 4*j.s.low
    unfold Level.high Level.low
    exact_mod_cast q
  have mild : 2*j.M.P.upper ≤ 3*j.M.P.lower := (limits j.s).2.2.2.2
  have stop₁ : r 14 ≤ b := by
    apply le_of_add_le_add_right (a:=j.M.P.upper)
    have bound : j.M.P.upper ≤ (↑(2:ℕ):Time)*j.M.P.lower := by
      rw [←NNReal.coe_le_coe] at rate ⊢
      push_cast at rate ⊢
      linarith [j.M.P.lower.coe_nonneg]
    exact (add_le_add_right bound _).trans ((low 14 2 (by decide)).trans later)
  refine j.three_contacts f (left.until right.first be) right ?_ ?_ ?_ ?_ stop₁
    (hit 4 (by decide)) (hit 9 (by decide)) (hit 14 (by decide))
  · exact (add_le_add_right mild _).trans (by simpa using low 0 3 (by decide))
  · exact (add_le_add_right rate _).trans (by simpa using low 4 4 (by decide))
  · exact (add_le_add_right rate _).trans (by simpa using low 9 4 (by decide))
  · have a := span 4 10 (by decide)
    norm_num at a
    refine a.trans (add_le_add_right ?_ _)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
end
end Gacs.Paper.Frontier.Stage
