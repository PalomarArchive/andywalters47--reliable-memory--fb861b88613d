module

public import Gacs.Paper.S15.Skirt

/-! Synchronous horizontal moves used by
15.5. Both rows of a horizontal interval
are checked. At a colony boundary record
the inward direction in the backwards
reading of the path. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {x y : ℤ} {n : ℕ} {j : Bool}

def face (x : ℤ) (n : ℕ) := atCell A (tick x n)

def shortClean (x : ℤ) (n : ℕ) :=
  ∀ i, x-1 ≤ i → i < x+2 → intact A i n ∧ intact A i (n-1)

/-- At the bottom the time window for
a horizontal edge has the previous row
and the new row. Row zero alone suffices
for a horizontal edge at time zero. -/
theorem right_grid (g : Grid A) (b : shortClean A x n)
    (k : siblings (face A x n) (face A (x+1) n) true) :
    rightLink A (tick x n) (tick (x+1) n) := by
  refine ⟨rfl,by simp [tick,g.width],Or.inl k,?_⟩
  rintro y ⟨l,r⟩ t i f
  simp only [tick,g.width,Nat.cast_one] at l r
  have h := b y (by omega) (by omega)
  simp only [tick,g.period,Ten.one] at i f
  rw [g.held y t]
  have p : ⌊t⌋₊ ≤ n := (Nat.floor_mono f).trans (by simp)
  have d : n ≤ ⌊t⌋₊ + 1 := by
    have v : (n:Time) < (⌊t⌋₊:Time)+1+1 := i.trans (add_lt_add_left (Nat.lt_floor_add_one t) _)
    have e : n < ⌊t⌋₊+1+1 := by exact_mod_cast v
    omega
  rcases (show ⌊t⌋₊ = n ∨ ⌊t⌋₊ = n-1 by omega) with e|e
  · rw [e]; exact h.1
  rw [e]; exact h.2

def approved (a b : Cell s) (j : Bool) :=
  ¬endCell j a.toHead ∨
    (ahead a b ∧ a.age.val < s.stop+delta ∧ b.age.val < s.stop+delta)

def sideways (p q : Event) :=
  horizontal A p q ∧ ∃ j, q.x = p.x + sign j ∧
    siblings (atCell A p) (atCell A q) j ∧ approved (atCell A p) (atCell A q) j

/-- A tested current sibling pair in
either orientation is a real sideways link.
The physical interval is measured from the
left-hand site irrespective of orientation. -/
theorem directed_side (g : Grid A) (p : y = x+sign j)
    (c : shortClean A (min x y) n)
    (d : siblings (face A x n) (face A y n) j)
    (t : approved (face A x n) (face A y n) j) :
    sideways A (tick x n) (tick y n) := by
  refine ⟨?_,j,p,d,t⟩
  cases j
  · have e : x = y+1 := by simp [sign] at p; omega
    have z := swap _ _ _ d
    rw [min_eq_right (by omega : y ≤ x)] at c
    rw [e] at z ⊢
    exact Or.inr (right_grid A g c z)
  · have e : y = x+1 := p
    rw [min_eq_left (by omega : x ≤ y)] at c
    rw [e] at d ⊢
    exact Or.inl (right_grid A g c d)

/-- Across an actual change of colony
the D13.6 position formula forces one
originating colony and actual directed
addresses. The two ages obey the cutoff. -/
theorem inward_case {p q : Event} (e : sideways A p q) :
    ∃ j, q.x = p.x+sign j ∧
      (index (atCell A q).toHead = index (atCell A p).toHead + sign j ∨
        ((atCell A q).addr.val = (atCell A p).addr.val+sign j ∧
          ahead (atCell A p) (atCell A q) ∧
          (atCell A p).age.val < s.stop+delta ∧ (atCell A q).age.val < s.stop+delta)) := by
  obtain ⟨_,j,z,k,g⟩ := e
  refine ⟨j,z,?_⟩
  rcases g with h|h
  · exact Or.inl ((same_colony k).mpr h)
  rcases k.2.2.1 with m|m
  · exact Or.inr ⟨m.2.1,h⟩
  exact Or.inl m.1

end
end Gacs.Paper.Fifteen
