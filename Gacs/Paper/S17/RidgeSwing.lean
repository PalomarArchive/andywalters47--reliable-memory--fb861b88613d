module

public import Gacs.Paper.S17.HeightsInFlight
public import Gacs.Paper.S17.Writers

/-! §17.2. Old and fresh members on opposite lips can first meet while a clock command is in flight. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground)
open Gap15 (Protocol)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t b : Time}
    {r : Rims s} {f : Gap15.Fields A} {z : Issuer s A.M} {p : Portal s A.M}
namespace Seam
variable {x y : ℕ → ℤ} {X Y A B : ℕ → Prop} {L r n l k u : ℕ}

/-- A nontrivial write remembers its observation date, sign and mark.
A read of a separated pair allows a synchronizing motion only. -/
structure Tilt (x y : ℕ → ℤ) (X Y A : ℕ → Prop) (L r n : ℕ) : Prop where
  read : r ≤ n
  lag : n ≤ r + L
  still : ∀ i, r ≤ i → i ≤ n → x i = x r ∧ (X i ↔ X r) ∧ (A i ↔ A r)
  change : x (n+1) = x n + 2 ∨ x (n+1) = x n - 2
  plus : x n < x (n+1) → ¬X r
  minus : x (n+1) < x n → X r
  raw : ¬linked (x r) (y r) → A r
  rise : linked (x r) (y r) → x n < x (n+1) → ¬Y r ∨ recentlyFree A r L
  fall : linked (x r) (y r) → x (n+1) < x n → Y r

def acts (x y : ℕ → ℤ) (X Y A : ℕ → Prop) (L n : ℕ) :=
  ∀ i, i < n → x (i+1) ≠ x i → ∃ r, Tilt x y X Y A L r i

def steady (x y : ℕ → ℤ) (n : ℕ) :=
  ∀ i k, i ≤ k → k ≤ n → linked (x i) (y i) → linked (x k) (y k)

/-- Reversing the viewpoints preserves earlier contact. -/
theorem steady.flip (h : steady x y n) : steady y x n :=
  fun i k a b g => reverse_link (h i k a b (reverse_link g))

/-- While one member waits, the other cannot initiate a meeting
from a separated pair entirely within an unmarked interval. -/
theorem marked_approach (q : Tilt y x Y X B L l k) (g : steady x y n)
    (mx : acts x y X Y A L n) (z : l ≤ r) (h : r ≤ k) (f : r ≤ n)
    (old : recentlyFree A r L) (near : linked (x r) (y r)) :
    linked (x l) (y l) := by
  by_contra far
  have holds (i : ℕ) (a : l ≤ i) (b : i ≤ r) : x i = x l := by
    induction i,a using Nat.le_induction with
    | base => rfl
    | succ i a ih =>
      have same := ih (by omega)
      by_cases next : x (i+1) = x i
      · exact next.trans same
      obtain ⟨s,p⟩ := mx i (by omega) next
      have c := p.read
      have d := q.lag
      have lost : ¬linked (x s) (y s) := by
        intro touch
        rcases le_total s l with m|m
        · exact far (g s l m (by omega) touch)
        rw [←(p.still i c le_rfl).1, same,(q.still s m (by omega)).1] at touch
        exact far touch
      exact False.elim (old i (by omega) (by omega) ((p.still i c le_rfl).2.2.mpr (p.raw lost)))
  rw [holds r z le_rfl, (q.still r z h).1] at near
  exact far near

/-- An increasing write cannot overlap a decreasing one at a contact
date, including when the first observer had no sibling yet. -/
theorem Tilt.compatible (p : Tilt x y X Y A L r n) (q : Tilt y x Y X B L l k)
    (g : steady x y u) (mx : acts x y X Y A L u) (mark : ∀ i, X i → A i)
    (lo : r ≤ u) (hi : u ≤ n) (fromY : l ≤ u) (endY : u ≤ k)
    (near : linked (x u) (y u)) (up : x n < x (n+1)) (dn : y (k+1) < y k) : False := by
  rw [(p.still u lo hi).1, (q.still u fromY endY).1] at near
  rcases le_total r l with h|h
  · obtain ⟨a,b,_⟩ := p.still l h (by omega)
    exact p.plus up (b.mp (q.fall (by rw [a]; exact reverse_link near) dn))
  obtain ⟨a,b,_⟩ := q.still r h (by omega)
  have touch : linked (x r) (y r) := by rwa [a]
  rcases p.rise touch up with c|c
  · exact c (b.mpr (q.minus dn))
  have seen := marked_approach q g mx h (by omega) lo c touch
  have d := q.lag
  exact c l h (by omega) (mark _ (q.fall (reverse_link seen) dn))

end Seam

end
end Gacs.Paper.Seventeen
