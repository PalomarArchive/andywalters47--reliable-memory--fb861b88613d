module

public import Gacs.Paper.Uniform.LivePhase

/-! §19.5. At every ordinary low row on the actual wave all observed ages are ≤3Q. Each individual site matching the synchronized trajectory has already completed Finish. No match at the endpoint or central pitch is needed. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave
open Nine Twelve Thirteen Seventeen Template Frontier Access
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section


namespace Scheduled
variable {s : Level} {t n : ℕ} {c : ℕ → Thirteen.Cell s}

private theorem endpoint (period : onePeriod true c s.Q) (j : ℕ) (h : j < s.Q) :
    (c 0).age.val ≤ (c j).age.val + j ∧ (c j).age.val ≤ (c 0).age.val + j := by
  induction j with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ j ih =>
    have b := ih (by omega)
    have r := period.2 _ h
    unfold Thirteen.common layer at r
    omega

theorem allLow (period : onePeriod true c s.Q) (low : 4*(c (s.Q/2)).age.val ≤ 3*s.Q)
    (j : ℕ) (h : j < s.Q) : (c j).age.val ≤ 3*s.Q := by
  have b := endpoint period (s.Q/2) (by omega)
  have a := endpoint period j h
  omega

theorem low_site {i : ℤ} (a : inside s i) (low : count s i t % s.U ≤ 3*s.Q)
    (lo : epoch s n ≤ t) (hi : t < epoch s (n+1)) :
    (n ≠ 0 → epoch s n + skew s i ≤ t) ∧
    t < epoch s n + 132*(3*s.Q+1) + skew s i := by
  have b := stages s
  have large : 12*s.Q < s.U := by unfold Level.U Level.stop;omega
  have r := sides s i a
  have w : n ≠ 0 → epoch s n + skew s i ≤ t := by
    intro nn
    by_contra fail
    have d : epoch s n = 132*(s.U*(n-1)) + 132*s.U := by
      unfold epoch
      conv => lhs;arg 2;arg 2;rw [show n = (n-1)+1 by omega]
      rw [Nat.mul_succ,Nat.mul_add]
    have z : count s i t = s.U*(n-1)+(t-skew s i-132*(s.U*(n-1)))/132 := by
      unfold count;omega
    rw [z,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)] at low
    omega
  have p : epoch s (n+1) = epoch s n + 132*s.U := by
    unfold epoch;rw [Nat.mul_succ,Nat.mul_add]
  rw [p] at hi
  have e : count s i t = s.U*n+(t-epoch s n-skew s i)/132 := by
    unfold count
    by_cases h : n = 0
    · subst n;simp [epoch]
    have := w h
    unfold epoch at *
    omega
  rw [e,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)] at low
  exact ⟨w,by omega⟩
end Scheduled

end
end Gacs.Paper.Uniform.Live.Desk.Wave

