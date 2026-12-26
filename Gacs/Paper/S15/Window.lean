module

public import Gacs.Paper.S15.Budget

/-! Page 153 only needs the corollary
beyond 10Q. Check what this does to the
scope of the protected-fragment test on
p.154. No claim is made about a full
running gap or simultaneous dynamics. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable (s : Level) {k L : ℕ}

/-- The nontrivial window in Corollary
15.13 can be used in this projected test.
Only the age inequalities are checked. -/
theorem useful_window (a : k ≤ s.Q) (b : L ≤ 50*s.Q) :
    k+9*L*p₂+4*purgeCalls+2 < s.stop ∧
      2*k+9*L*p₂ < 2*s.U ∧ L < s.Q^2 := by
  have p := s.plan.large
  have q := s.plan.wide
  have r : 17010 ≤ s.plan.R :=
    (Nat.mul_le_mul_left 210 (Nat.pow_le_pow_left q 2)).trans
      (Nat.le_of_dvd (by omega) s.plan.aligned)
  have u : 81 ≤ s.next.P :=
    (Nat.pow_le_pow_left q 2).trans (Nat.pow_le_pow_right
      (by omega : 0 < s.plan.a) (by omega : 2 ≤ s.n+1+1))
  have h : 1377810*s.Q ≤ s.plan.R*s.next.P*s.Q :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul r u)
  have w := (stages s).1
  have m : 210*s.Q ≤ s.Q^2 := by rw [sq]; exact Nat.mul_le_mul_right _ w
  have e : k+9*L*p₂+4*purgeCalls+2 < s.stop := by
    unfold Level.stop Level.growing
    norm_num [p₂,p₀,delta,healSpan,purgeCalls]
    omega
  have t := stages s
  exact ⟨e,by omega,by omega⟩

/-- Even for 10Q < L ≤ 50Q the p.154
threshold by itself does not exclude all
five-site protected projections. The
exposed starting cell and connection to
P₁ still need separate treatment. -/
theorem old_in_window (a : k ≤ s.Q) (b : 10*s.Q < L) (d : L ≤ 50*s.Q) :
    10*s.Q < L ∧ L < s.Q^2 ∧ 2*k+9*L*p₂ < 2*s.U ∧
    ∃ u : StageDate s, ∀ θ, ∀ z, five z → ∀ n, n ≤ 4*purgeCalls+1 →
      let row := marchFive s u θ n
      k+9*L*p₂ < (row z).age.val ∧ (row z).age.val < s.stop ∧
        ∀ seen, ¬purge (atBody row z) seen := by
  obtain ⟨h,q,t⟩ := useful_window s a d
  let u : StageDate s := ⟨⟨k+9*L*p₂,by have := stages s; omega⟩,h⟩
  refine ⟨b,t,q,u,?_⟩
  intro θ z p n j
  exact ⟨(test_old s u θ (n := n) p k L le_rfl).2,(young_five s u θ p j).1,fun seen =>
    (sheltered s u θ p j seen).2⟩

end
end Gacs.Paper.Fifteen
