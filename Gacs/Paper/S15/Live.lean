module

public import Gacs.Paper.S15.Grid

/-! Vertical predecessors in Lemma 15.5.
A clean pair on consecutive rows gives a
non-short vertical link from any live old cell. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D) {x : ℤ} {n : ℕ}

def liveAt (i : ℤ) (m : ℕ) := (A.F (A.h i m)).kind.live

/-- The held letter at an arbitrary time
in the half-open row interval is the one at
its integer left endpoint. -/
theorem on_row (g : Grid A) {b : Time}
    (l : (n:Time) ≤ b) (r : b < (n+1:ℕ)) : A.h x b = A.h x n := by
  have k : ⌊b⌋₊ = n := (Nat.floor_eq_iff zero_le).mpr ⟨l,by simpa using r⟩
  rw [g.held _ b,k]

/-- In particular a current integer row
is the exact left limit at the following date. -/
theorem old_row (g : Grid A) :
    leftValue A.h x ↑(n+1) (A.h x n) :=
  ⟨n,by simp,fun _ l r => on_row A g l.le r⟩

/-- The only site in a unit cell body is
the starting base. Both endpoint flags are
necessary in this closed-interval definition. -/
theorem body_grid (g : Grid A) (d : intact A x n) (f : intact A x (n+1)) :
    ∀ y ∈ body x A.M.B, ∀ b ∈ Set.Icc (n:Time) ↑(n+1), A.h y b ∉ A.M.L.bad := by
  rintro y ⟨l,r⟩ b ⟨i,j⟩
  rw [g.width] at r
  have k : y = x := by omega
  subst y
  rcases lt_or_eq_of_le j with t|t
  · rw [on_row A g i t]; exact d
  rw [t]; exact f

/-- Consecutive clean endpoints give an
actual vertical step with both endpoints switches
and no switches strictly inside. -/
theorem grid_vertical (g : Grid A) (d : intact A x n) (f : intact A x (n+1))
    (l : liveAt A x n) : vertical A (tick x n) (tick x (n+1)) ∧
      switch A.h x n ∧ switch A.h x ↑(n+1) := by
  refine ⟨⟨rfl,by simp [tick],l,body_grid A g d f,?_⟩,g.change x _ d,g.change x _ f⟩
  rintro t ⟨k,e⟩ w
  obtain ⟨j,rfl⟩ := switches_integer g.held w
  simp only [tick,Nat.cast_lt] at k e
  omega

/-- The vertical predecessor costs one
steep step, without using any extra allowance
for either endpoint. -/
theorem vertical_step (g : Grid A) (d : intact A x n) (f : intact A x (n+1))
    (l : liveAt A x n) : steep A (tick x n) (tick x (n+1)) :=
  Or.inl (grid_vertical A g d f l)

end
end Gacs.Paper.Fifteen
