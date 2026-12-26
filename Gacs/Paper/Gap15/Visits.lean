module

public import Gacs.Paper.Gap15.Progress

/-! G → 15.12. Locate an actual earlier donor for a return to a supporting site, including skipped inner sites. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

/-- Signed distance from the fixed lattice origin. A revival
enters the immediately adjoining site. A death may expose a
more distant survivor in the running-gap argument. -/
structure Route (n : ℕ) where
  x : ℕ → ℤ
  jump : ∀ i < n, x (i+1) = x i-1 ∨ x i < x (i+1)

namespace Route
variable {n : ℕ} (r : Route n) {i j k : ℕ}

def peak (i : ℕ) := ((Finset.range (i+1)).sup' (by simp) r.x)
def debt (i : ℕ) := (r.peak i-r.x i).toNat
def visit (j i : ℕ) :=
  j ≤ i ∧ r.x j = r.x i ∧ ∀ u, j ≤ u → u ≤ i → r.x u ≤ r.x i

/-- Every visited position lies under the furthest inward site. -/
theorem before (h : j ≤ i) : r.x j ≤ r.peak i :=
  Finset.le_sup' r.x (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

/-- A bound on the excursion applies to the peak as well. -/
theorem under (u : ℤ) (h : ∀ j ≤ i, r.x j ≤ u) : r.peak i ≤ u :=
  Finset.sup'_le _ _ fun j k => h j (Nat.le_of_lt_succ (Finset.mem_range.mp k))

/-- The running maximum is nondecreasing. -/
theorem mono (h : i ≤ j) : r.peak i ≤ r.peak j :=
  r.under _ fun _ k => r.before (k.trans h)

/-- The debt is the realized physical distance to the peak. -/
theorem value (i : ℕ) : r.x i + r.debt i = r.peak i := by
  have b := r.before (le_refl i)
  unfold debt
  omega

/-- A closed excursion on the outer side has the same peak
at both ends. No monotonicity of the visible edge is required. -/
theorem same (g : r.visit j i) : r.peak j = r.peak i := by
  refine le_antisymm (r.mono g.1) (r.under _ fun k h => ?_)
  rcases le_total k j with a|a
  · exact r.before a
  exact (g.2.2 _ a h).trans (g.2.1.ge.trans (r.before le_rfl))

/-- The debt is unchanged at a return. -/
theorem balance (g : r.visit j i) : r.debt j = r.debt i := by
  unfold debt
  rw [r.same g,g.2.1]

/-- An outward move adds precisely one to the debt. -/
theorem push (g : r.x (i+1) = r.x i-1) : r.debt (i+1) = r.debt i+1 := by
  have u : r.peak (i+1) ≤ r.peak i := by
    refine r.under _ fun k h => ?_
    rcases Nat.lt_or_eq_of_le h with e|e
    · exact r.before (Nat.le_of_lt_succ e)
    subst k
    exact g.le.trans ((sub_le_self _ (by decide)).trans (r.before le_rfl))
  have l : r.peak i ≤ r.peak (i+1) := r.mono (Nat.le_succ i)
  have v := r.value (i+1)
  have w := r.value i
  omega

/-- If an inward move ends at or before the previous peak the
parent was visited earlier. Take the last outward departure
through this position. The entire intervening path is outside it. -/
theorem revisit (h : i < n) (up : r.x i < r.x (i+1))
    (old : r.x (i+1) ≤ r.peak i) :
    ∃ j, j < i ∧ r.visit j (i+1) ∧ r.x (j+1) = r.x j-1 := by
  let L := (Finset.range (i+1)).filter fun t => r.x (i+1) ≤ r.x t
  have e : L.Nonempty := by
    by_contra p
    have l : r.peak i ≤ r.x (i+1)-1 := by
      refine r.under _ fun t m => ?_
      have f : ¬r.x (i+1) ≤ r.x t := fun v =>
        p ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),v⟩⟩
      omega
    omega
  let j := L.max' e
  have b := Finset.mem_filter.mp (Finset.max'_mem L e)
  have k : j ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp b.1)
  have a : r.x (i+1) ≤ r.x j := b.2
  have t : j < i := lt_of_le_of_ne k (fun v => by rw [v] at a; omega)
  have recent (u : ℕ) (l : j < u) (g : u ≤ i) : r.x u < r.x (i+1) :=
    lt_of_not_ge fun p => l.not_ge (Finset.le_max' L u (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),p⟩))
  have q := recent (j+1) (by omega) t
  have step := r.jump j (t.trans h)
  have pos : r.x j = r.x (i+1) := by omega
  refine ⟨j,t,⟨by omega,pos,?_⟩,by omega⟩
  intro u y z
  rcases y.eq_or_lt with v|v
  · rw [← v,pos]
  rcases z.eq_or_lt with w|w
  · rw [w]
  exact (recent u v (by omega)).le

end Route

namespace Route
variable {n : ℕ} (r : Route n) {i j k : ℕ}

/-- A marked site always starts its own charged interval.
Otherwise keep only the first visit after the previous higher site. -/
def keep (marked : ℕ → Bool) (i : ℕ) :=
  marked i = true ∨ ∀ j, r.visit j i → j = i

/-- Every visit has a retained start at the same physical position.
A discarded return is necessarily unmarked. -/
theorem pick (marked : ℕ → Bool) (i : ℕ) :
    ∃ j, r.visit j i ∧ r.keep marked j ∧ (j = i ∨ marked i = false) := by
  have self : r.visit i i := ⟨le_rfl,rfl,fun k a b => by rw [le_antisymm b a]⟩
  by_cases h : marked i = true
  · exact ⟨i,self,Or.inl h,Or.inl rfl⟩
  have e : ∃ j, r.visit j i := ⟨i,self⟩
  have u := Nat.find_spec e
  refine ⟨Nat.find e,u,Or.inr ?_,Or.inr (Bool.eq_false_iff.mpr h)⟩
  intro k w
  apply le_antisymm w.1
  apply Nat.find_min' e
  refine ⟨w.1.trans u.1,w.2.1.trans u.2.1,?_⟩
  intro t a b
  rcases le_total t (Nat.find e) with m|m
  · exact (w.2.2 t a m).trans u.2.1.le
  exact u.2.2 t m b

end Route

end
end Gacs.Paper.Gap15
