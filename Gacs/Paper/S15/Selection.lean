module

public import Gacs.Paper.S15.TickAges

/-! The three clean updates at p.156.
Separate the two inward animation tests
from the search for a new right edge.
The least-position assertion is a real
selection test, not an age premise for
the new interval. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {g : Time → OpenGap} {a k f n L : ℕ} {x y : ℤ}

def candidates (k f n : ℕ) (r : ℤ) :=
  {x | r < x ∧ inCell A (tick x n) ∧ ¬youngAt A k f n x}

def afterDeath (g : Time → OpenGap) (k f n : ℕ) :=
  let r := (g n).r
  let r' := (g (↑(n+1:ℕ))).r
  r' ≤ r ∨
    (¬liveAt A r (n+1) ∧ IsLeast (candidates A k f (n+1) r) r')

structure RulesAt (g : Time → OpenGap) (k f n : ℕ) : Prop where
  left : (g n).l ≤ (g (↑(n+1:ℕ))).l
  first : ∀ x y, caseOne A g (tick x n) (tick y (n+1))
  second : ∀ x y, caseTwo A g (tick x n) (tick y (n+1))
  third : afterDeath A g k f n

/-- When the right end jumps forward,
any new live point inside or at the old
right edge which has entered the gap is
a sufficiently young germ by selection.
Nothing is supposed about its predecessor. -/
theorem selected (d : Grid A) (h : afterDeath A g k f n)
    (u : a ≤ f) (v : f ≤ n+1)
    (e : (g n).r ≤ x) (m : x < (g ↑(n+1:ℕ)).r)
    (c : inCell A (tick x (n+1))) (l : liveAt A x (n+1)) :
    (atCell A (tick x (n+1))).kind = .germ ∧
      rightAgeAt A a k (tick x (n+1)) := by
  rcases h with b|⟨w,t⟩
  · exact False.elim (m.not_ge (b.trans e))
  rcases e.eq_or_lt with y|y
  · subst x
    contradiction
  apply passed_age A d u v
  exact by_contradiction fun j => m.not_ge (t.2 ⟨y,c,j⟩)

/-- An actual parental step to an
old interior position cannot have entered
from either old boundary under cases 1–2.
No exposure of the new edge is required. -/
theorem interior_parent (d : Grid A) (u : RulesAt A g k f n)
    (h : transfers A (tick y n) (tick x (n+1)))
    (b : inside (g ↑(n+1:ℕ)) x) (l : x < (g n).r) :
    inside (g n) y := by
  have j : |y-x| = A.M.B := h.elim (fun t => (parent_link A _ _ t).2.1)
    (fun t => (germ_data A t).2.1)
  have p := le_of_eq j
  rw [abs_le,d.width] at p
  have w : (tick x (n+1)).t = (tick y n).t+1 := by simp [tick]
  have m := u.left
  unfold inside at b
  constructor
  · by_contra z
    have t : x = y+1 := by omega
    have r := u.first y x (show y = (g n).l by omega) t w (moves_right A d h t)
    exact b.1.ne r
  by_contra z
  have t : y = x+1 := by omega
  have r := u.second y x (show y = (g n).r by omega) t w (moves_left A d h t)
  exact b.2.ne r.symm

end
end Gacs.Paper.Fifteen
