module

public import Gacs.Paper.S15.Shelter

/-! Nonempty parameter range for the p.154
age condition together with the p.148
protected fragment. Other hypotheses of
Lemma 15.12 are not used or asserted. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable (s : Level) {k L : ℕ}

/-- At every level there is enough
scheduled growth time for germ stages
starting past the p.154 threshold, for
all k and L up to the colony length. -/
theorem stage_room (a : k ≤ s.Q) (b : L ≤ s.Q) :
    k+9*L*p₂+4*purgeCalls+2 < s.stop := by
  have p := s.plan.large
  have q := s.plan.wide
  have r : 17010 ≤ s.plan.R :=
    (Nat.mul_le_mul_left 210 (Nat.pow_le_pow_left q 2)).trans
      (Nat.le_of_dvd (by omega) s.plan.aligned)
  have u : 9 ≤ s.next.P := q.trans (Eleven.divides_colony s.plan (s.n+1)).1
  have h : 153090*s.Q ≤ s.plan.R*s.next.P*s.Q :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul r u)
  have w := (stages s).1
  unfold Level.stop Level.growing
  norm_num [p₂,p₀,delta,healSpan,purgeCalls]
  omega

/-- The threshold on p.154 alone cannot
eliminate this exception. Even with k and L
in the displayed range, all five letters
can simultaneously meet it for over four
purge times with no exposed edges and no
Purge, whatever the stored depth fields. -/
theorem older_guard (a : k ≤ s.Q) (b : L ≤ s.Q) :
    ∃ u : StageDate s, ∀ θ, ∀ z, five z → ∀ n, n ≤ 4*purgeCalls+1 →
      let row := marchFive s u θ n
      (row z).kind = .germ ∧ k+9*L*p₂ < (row z).age.val ∧
      (row z).age.val < s.stop ∧ ¬gGrowing (row z) ∧ stageUpdate (row z) = row z ∧
      (∀ j, ¬exposed (atBody row z) j) ∧ ∀ seen, ¬purge (atBody row z) seen := by
  have h := stage_room s a b
  let u : StageDate s := ⟨⟨k+9*L*p₂,by have := stages s; omega⟩,h⟩
  refine ⟨u,?_⟩
  intro θ z p n t
  obtain ⟨j,k⟩ := test_old s u θ (n := n) p k L le_rfl
  obtain ⟨w,g,e⟩ := young_five s u θ p t
  exact ⟨j,k,w,g,e,(sheltered s u θ p t (fun _ => count 1)).1,fun d =>
    (sheltered s u θ p t d).2⟩

end
end Gacs.Paper.Fifteen
