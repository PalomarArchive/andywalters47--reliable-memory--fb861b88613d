module

public import Gacs.Paper.S17.Earliest

/-! Lemma 17.2(4–5) → §20.2. A filled interval must have
acquired a sibling edge on one of its two boundaries. The
direction is forced at an actual colony endpoint. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell)
open Gap15 (Protocol near)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t : Time}
    {l r : ℕ} {f : Gap15.Fields A}

def entryEdge (A : Scene s S D) (x : ℤ) (a t : Time) (i : ℕ) :=
  ∃ u, u ≤ t ∧ (received A (baseAt A x i) a u true ∨
    received A (baseAt A x (i+1)) a u false) ∧ joint A x u i

/-- An installation somewhere in the opening must have
entered through an edge at its left or right. A donor beyond
the legal addresses is excluded by the actual Member wish. -/
theorem subgap (P : Protocol f) (q : Ground A) (k : a ≤ t) (c : l < r)
    (h : ∀ i, l ≤ i → i < r → ¬member A (baseAt A x i) a)
    (g : ∀ i, l ≤ i → i < r → member A (baseAt A x i) t)
    (j : ∀ i, l ≤ i → i < r → FrontTests A (baseAt A x i) a t)
    (y : ∀ i, l ≤ i → i < r → young A (baseAt A x i) a t)
    (z : ∀ i, l ≤ i → i < r → ∀ u, a ≤ u → u ≤ t → member A (baseAt A x i) u →
      (row A x u i).addr.val = i) :
    (0 < l ∧ entryEdge A x a t (l-1)) ∨ (r < s.Q ∧ entryEdge A x a t (r-1)) := by
  obtain ⟨i,b,o,m,d,e,no₀⟩ := earliest q k c h g
  obtain ⟨w,v,lo,hi,n,real₀,ad,sib⟩ := e.before P q (j i o m) d (y i o m)
  have ai := z i o m b e.later.le d e.new
  change innerAddr s ((row A x b i).addr.val + sign w) at ad
  rw [ai] at ad
  cases w
  · simp only [sign,Bool.false_eq_true,ite_false,innerAddr] at ad
    have loc : near A (baseAt A x i) false = baseAt A x (i-1) := by
      simp [Gap15.near,Ten.shift,baseAt,Nat.cast_sub (show 1 ≤ i by omega)]
      ring
    rw [loc] at n sib
    have eq : l = i := by
      by_contra z₀
      exact no₀ (i-1) (by omega) (by omega) v lo hi n
    left
    subst l
    refine ⟨by omega,b,d,?_⟩
    rw [joint,Nat.sub_add_cancel (show 1 ≤ i by omega)]
    exact ⟨Or.inr real₀,swap _ _ _ sib⟩
  simp only [sign,ite_true,innerAddr] at ad
  have loc : near A (baseAt A x i) true = baseAt A x (i+1) := by
    simp [Gap15.near,Ten.shift,baseAt]
    ring
  rw [loc] at n sib
  have eq : r = i+1 := by
    by_contra z₀
    exact no₀ (i+1) (by omega) (by omega) v lo hi n
  right
  subst r
  exact ⟨by omega,b,d,Or.inl real₀,sib⟩

end
end Gacs.Paper.Seventeen
