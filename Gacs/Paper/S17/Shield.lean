module

public import Gacs.Paper.S17.Barrier

/-! Lemma 17.2(4) to §20. A saturated age discrepancy cannot be
relayed across two clean neighbours before the freeze arrives.
The estimate is in actual local calls, with no synchrony premise. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} (r : PreMark s)

/-- Every rise costs a reload. During fewer than a full cycle even
the first rise leaves too little time for a second rise. -/
theorem one_rise (p : r.n < p₁) (i : ℕ) (k : i ≤ r.n) :
    before r 0 ≤ before r i ∧
    (before r i = before r 0 ∨
      (before r i = before r 0 + 2 ∧ p₁ + 1 ≤ (r.count i).val + i)) := by
  induction i with
  | zero => exact ⟨le_rfl,Or.inl rfl⟩
  | succ i ih =>
    have z := ih (by omega)
    have d := next_pause (r.seen i) (r.count i)
    rw [← r.clock i k] at d
    rcases pre_step r k with q|⟨q,g⟩
    · omega
    have m : (r.count i).val = 1 := by
      have t : (march (r.seen i) (r.count i)).1 ≠ (r.seen i).center := by
        intro j
        have b : before r (i+1) = before r i := by
          unfold before height centerDist
          rw [r.old i k,r.time i k,r.read i k,j,(Fourteen.offset_zero _ _).mpr rfl,add_zero]
        omega
      exact ((Thirteen.moves _ _).mp t).1
    omega

/-- A countdown with measured reserve at least n holds the age
for all shorter prefixes even when the neighbourhood changes. -/
theorem protected_prefix {i : ℕ} (p : i ≤ r.n) (m : i < (r.count 0).val) :
    before r i = before r 0 := by
  have w := not_yet r.seen r.count i (fun u k => r.clock u (by omega)) m
  induction i with
  | zero => rfl
  | succ i ih =>
    have q := ih (by omega) (by omega) (fun u k => w u (by omega))
    unfold before height centerDist at q ⊢
    rw [r.old i p,r.time i p,r.read i p,w i (by omega),
      (Fourteen.offset_zero _ _).mpr rfl,add_zero]
    exact q

/-- Every time the blocking neighbour is seen the exclusion
interval is renewed. If it blocks until every remaining suffix is
shorter than that interval, the anchor is retained throughout. -/
theorem pinned (k : ∀ i, i < r.n → i+pause ≤ r.n → ¬mayMarch (r.seen i))
    (g : pause ≤ (r.count 0).val) :
    before r r.n = before r 0 := by
  have z : ∀ i, i ≤ r.n →
      before r i = before r 0 ∧ min pause (r.n-i+1) ≤ (r.count i).val := by
    intro i
    induction i with
    | zero => intro; exact ⟨rfl,(min_le_left _ _).trans g⟩
    | succ i ih =>
      intro d
      obtain ⟨a,b⟩ := ih (by omega)
      by_cases x : mayMarch (r.seen i)
      · have w : r.n < i+pause := lt_of_not_ge (fun u => k i d u x)
        have e : (march (r.seen i) (r.count i)).1 = (r.seen i).center := by
          by_contra u
          have y := ((Thirteen.moves _ _).mp u).1
          omega
        have t := next_pause (r.seen i) (r.count i)
        rw [← r.clock i d] at t
        refine ⟨?_,by omega⟩
        unfold before height centerDist at a ⊢
        rw [r.old i d,r.time i d,r.read i d,e,
          (Fourteen.offset_zero _ _).mpr rfl,add_zero]
        exact a
      obtain ⟨l,y⟩ := bypass (r.seen i) (r.count i) x
      change (march _ _).1 = _ at l
      change pause ≤ (resumed _ _).val at y
      rw [← r.clock i d] at y
      refine ⟨?_,(min_le_left _ _).trans y⟩
      unfold before height centerDist at a ⊢
      rw [r.old i d,r.time i d,r.read i d,l,
        (Fourteen.offset_zero _ _).mpr rfl,add_zero]
      exact a
  exact (z r.n le_rfl).1

end
end Gacs.Paper.Seventeen
