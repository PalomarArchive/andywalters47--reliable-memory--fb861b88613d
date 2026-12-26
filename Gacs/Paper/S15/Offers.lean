module

public import Gacs.Paper.S15.Eligible

/-! Persistence of the 14.14 direction
through repeated 14.15 writes on unchanged
germ addresses. A fresh cell's initial wishes
are a separate local requirement. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type}

def directedWishes (u : Actor s) :=
  u.kind = .germ → ∀ j, u.wish j = .germ → j = decide (center s < u.addr.val)

def stays (x y : Actor s) :=
  x.kind = .germ ∧ y.addr = x.addr ∧
    ∃ p : Sprout s, p.toActor = x ∧ ∃ r : Time,
      ∀ j, y.wish j = (gOffer p r j).getD (x.wish j)

/-- Every correctly directed wish is
preserved or replaced by a fresh directed
offer on the same address. No assumption on
how many unsuccessful attempts elapsed. -/
theorem stays_directed {x y : Actor s}
    (d : directedWishes x) (s' : stays x y) : directedWishes y := by
  obtain ⟨p,e,z,h,r,t⟩ := s'
  intro _ j k
  rw [e]
  rw [t j] at k
  cases g : gOffer z r j with
  | none =>
    rw [g] at k
    exact d p j k
  | some a =>
    rw [g] at k
    change a = .germ at k
    subst a
    have q := ((g_offer z r j).mp g).2.1
    rw [← h]; exact q

variable (A : Scene s S D)

def wishWrites :=
  ∀ u y, Ten.produced A.M.L A.M.Tr u y → (A.F y).kind = .germ →
    (∀ j, (A.F y).wish j ≠ .germ) ∨ stays (A.F u.center) (A.F y)

def authored (x : ℤ) (n : ℕ) := directedWishes (A.F (A.h x n))

/-- A table with initially neutral wishes
and exactly the old-or-new 14.15 assignment
on continuing germs propagates the direction
test on a genuine update. -/
theorem authored_step (z : wishWrites A) {x : ℤ} {n : ℕ}
    (p : producedRow A x n) (b : authored A x n) :
    authored A x (n+1) := by
  intro k j f
  rcases z _ _ p k with h|h
  · exact False.elim (h j f)
  exact stays_directed b h k j f

/-- The one-row past of any site of the
backward cone stays in that cone. -/
theorem cone_predecessor {i j k : ℤ} {n t : ℕ}
    (b : cone i n j (t+1)) (d : |k-j| ≤ 1) : cone i n k t := by
  obtain ⟨x,y⟩ := b
  rw [abs_le] at d y
  exact ⟨by omega,by rw [abs_le]; omega⟩

/-- In a clean cone the local written
transition propagates directed wishes from
its bottom row to all its later points. -/
theorem authored_cone (g : Grid A) (z : wishWrites A)
    {x : ℤ} {a n : ℕ}
    (clean : ∀ y t, a ≤ t → cone x n y t → intact A y t)
    (initial : ∀ y, cone x n y a → authored A y a) :
    ∀ y t, a ≤ t → cone x n y t → authored A y t := by
  intro y t
  induction t generalizing y with
  | zero =>
    intro d p
    have e : a = 0 := by omega
    subst a
    exact initial _ p
  | succ t ih =>
    intro d p
    rcases lt_or_eq_of_le d with l|l
    · have f : a ≤ t := by omega
      have k : soundRow A y t := fun _ h => clean _ _ f (cone_predecessor p h)
      exact authored_step A z (g.correct y t (clean y _ d p) k)
        (ih y f (cone_predecessor p (by simp)))
    subst a
    exact initial _ p

end
end Gacs.Paper.Fifteen
