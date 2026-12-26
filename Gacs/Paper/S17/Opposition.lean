module

public import Gacs.Paper.S17.After

/-! Lemma 17.2 to §§19–20, simultaneous and overlapping Glue.
Down denotes the negative frozen correction sign. Guarded
positive March and Finish have instead a whole lag interval
free of such a request, supplied by their own old countdown. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {X Y : ℕ → Prop} {x y : ℕ → ℤ} {u v i j t n L : ℕ}

def recentlyFree (X : ℕ → Prop) (u L : ℕ) := ∀ r, r ≤ u → u ≤ r+L → ¬X r

structure Permission (X Y : ℕ → Prop) (u t L : ℕ) (e : ℤ) : Prop where
  read : u ≤ t
  held : ∀ i, u ≤ i → i ≤ t → (X i ↔ X u)
  lag : t ≤ u+L
  plus : 0 < e → ¬X u ∧ (¬Y u ∨ recentlyFree X u L)
  minus : e < 0 → X u ∧ Y u

/-- If a decrease and an increase were both pending against
one another, the later observation would encounter either the
wrong sign or a recently blocked advance. -/
theorem not_opposite {e f : ℤ} (p : Permission X Y u i L e)
    (q : Permission Y X v j L f) (k : v ≤ i) (l : u ≤ j)
    (r : 0 < e) (s : f < 0) : False := by
  obtain ⟨m,a⟩ := p.plus r
  obtain ⟨b,c⟩ := q.minus s
  rcases le_total u v with h|h
  · exact m ((p.held v h k).mp c)
  rcases a with d|d
  · exact d ((q.held u h l).mpr b)
  exact d v h (l.trans q.lag) c

/-- Consequently the signs of writes with overlapping pending
intervals agree, even when one site's actual observation is older. -/
theorem compatible {e f : ℤ} (p : Permission X Y u i L e)
    (q : Permission Y X v j L f) (k : v ≤ i) (l : u ≤ j) : sameSign e f := by
  have a := not_opposite p q k l
  have b := not_opposite q p l k
  unfold sameSign
  by_cases ep : 0 < e
  · exact Or.inl ⟨ep.le,le_of_not_gt (a ep)⟩
  by_cases fp : 0 < f
  · exact Or.inl ⟨le_of_not_gt (b fp),fp.le⟩
  omega

def permits (x y : ℕ → ℤ) (X Y : ℕ → Prop) (L n : ℕ) :=
  ∀ t, t < n → x (t+1) ≠ x t →
    ∃ u, u ≤ t ∧ (∀ i, u ≤ i → i ≤ t → x i = x t) ∧
      (linked (x u) (y u) → linked (x (t+1)) (y u) ∧ Permission X Y u t L (motion x t))

/-- Permission at each actual old observation is enough to exclude
every overlapping adverse motion in a previously linked prefix. -/
theorem isolated (p : permits x y X Y L n) (q : permits y x Y X L n) :
    isolatedRead x y n := by
  intro t m z e
  obtain ⟨u,k,w,b⟩ := p t m e
  obtain ⟨j,a⟩ := b (z u k)
  refine ⟨u,k,w,fun _ => j,?_⟩
  intro i l f
  by_cases d : y (i+1) = y i
  · unfold sameSign motion
    omega
  obtain ⟨v,g,_,r⟩ := q i (f.trans_lt m) d
  have y₀ := (r (reverse_link (z _ (g.trans f)))).2
  exact compatible a y₀ (g.trans f) l

/-- An originally good pair keeps a legal height difference under
all these writes up to the deadline. -/
theorem continued (b : linked (x 0) (y 0)) (p : permits x y X Y L n)
    (q : permits y x Y X L n) : ∀ t, t ≤ n → linked (x t) (y t) :=
  glued b (isolated p q) (isolated q p)

end
end Gacs.Paper.Seventeen
