module

public import Gacs.Paper.S15.Arrival

/-! Trace construction of 15.5. At the
lowest clock ordinary steep steps last
one exact period. Stop at the p.134 start
of a germ (#4141), not at every animation.
Report two possible obstructions separately. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {x : ℤ} {n : ℕ}

def seed (q : Event) :=
  ∃ z, leftValue A.h q.x q.t z ∧ (A.F z).kind = .latent ∧
    (atCell A q).toHead = germ (A.F z).toHead

def newGerm (q : Event) :=
  (atCell A q).kind = .germ ∧
    ∃ z, leftValue A.h q.x q.t z ∧ (A.F z).kind = .latent

def grown (q : Event) := newGerm A q ∧ ¬seed A q

def markBelow (y : ℤ) (t : ℕ) :=
  ∃ m, t = m+1 ∧ ∃ z, |z-y| ≤ 1 ∧ ¬intact A z m

def obstruction (y : ℤ) (t : ℕ) :=
  markBelow A y t ∨ grown A (tick y t)

/-- The additional birth reading used on
p.154 has exactly age zero and retained color,
with its address at the center as on p.134. -/
theorem birth_data {p : Event} (g : seed A p) :
    newGerm A p ∧ (atCell A p).age.val = 0 ∧ (atCell A p).addr.val = center s ∧
      ∃ z, leftValue A.h p.x p.t z ∧ (atCell A p).color = (A.F z).color := by
  obtain ⟨z,l,t,h⟩ := g
  refine ⟨⟨?_,_,l,t⟩,?_,?_,z,l,?_⟩ <;> rw [h] <;> rfl

/-- At a clean live bottom point, either a
genuine steep predecessor exists, a germ started
as specified on p.134, or the predecessor row
is damaged nearby or there was a different germ
activation outside the nongerm parent statement. -/
theorem grid_back (g : Grid A) (r : LetterRules A)
    (h : intact A x (n+1)) (l : liveAt A x (n+1)) :
    seed A (tick x (n+1)) ∨ obstruction A x (n+1) ∨
      ∃ y, |y-x| ≤ 1 ∧ intact A y n ∧ liveAt A y n ∧
        steep A (tick y n) (tick x (n+1)) := by
  by_cases e : intact A x n ∧ liveAt A x n
  · exact Or.inr (Or.inr ⟨x,by simp,e.1,e.2,vertical_step A g e.1 h e.2⟩)
  by_cases k : soundRow A x n
  · have b : ¬liveAt A x n := fun f => e ⟨k _ (by simp),f⟩
    by_cases z : (A.F (A.h x ↑(n+1))).kind = .germ
    · have y : newGerm A (tick x (n+1)) :=
        ⟨z,_,old_row A g,old_latent A r (g.correct _ _ h k) l b⟩
      by_cases t : seed A (tick x (n+1))
      · exact Or.inl t
      exact Or.inr (Or.inl (Or.inr ⟨y,t⟩))
    obtain ⟨y,i,a,w,v⟩ := grid_parent A g r h k l b z
    exact Or.inr (Or.inr ⟨y,i.le,a,w,Or.inr v⟩)
  unfold soundRow at k
  push Not at k
  exact Or.inr (Or.inl (Or.inl ⟨n,rfl,k⟩))

/-- A latent-to-germ activation has no
incoming steep link under literal D15.1.
The restriction in L14.18(a) matters here,
including for a germ made by Adapt. -/
theorem germ_break (g : Grid A) {p q : Event} (k : newGerm A q) :
    ¬steep A p q := by
  rintro (⟨v,_⟩|⟨_,_,_,_,_,e,_⟩)
  · obtain ⟨a,l,b⟩ := vertical_old A (right_discrete g.held) v
    obtain ⟨z,m,c⟩ := k.2
    rw [left_unique l m] at b
    exact b.2 c
  exact e k.1

end
end Gacs.Paper.Fifteen
