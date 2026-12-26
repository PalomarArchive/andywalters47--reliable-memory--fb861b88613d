module

public import Gacs.Paper.S17.RidgeSwing

/-! §17.2. Two clocks cannot break their first link by writing across it from prior reads. -/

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

def aims (x y : ℕ → ℤ) (r n : ℕ) :=
  (x n < x (n+1) → x r < y r) ∧ (x (n+1) < x n → y r < x r)

/-- Restrict the history of links to an earlier cut. -/
theorem steady.before (h : steady x y n) (b : k ≤ n) : steady x y k :=
  fun i j s t => h i j s (t.trans b)

/-- Restrict the ledger of earlier writes. -/
theorem acts.before (h : acts x y X Y A L n) (b : k ≤ n) : acts x y X Y A L k :=
  fun i t => h i (t.trans_le b)

/-- No intervening neighboring command crosses a pending write's target.
At the exact crossing instant opposite directions would be required. -/
theorem Tilt.facing (p : Tilt x y X Y A L r n)
    (g : steady x y n) (mx : acts x y X Y A L n) (my : acts y x Y X B L n)
    (mark : ∀ i, X i → A i) (mark' : ∀ i, Y i → B i)
    (d : ∀ i, i ≤ n → x i ≠ y i) (aim : aims x y r n) : aims x y n n := by
  have side (i : ℕ) (s : r ≤ i) (t : i ≤ n) : aims x y i n := by
    induction i,s using Nat.le_induction with
    | base => exact aim
    | succ i s ih =>
      have b : i ≤ n := by omega
      have eq : x (i+1) = x i := (p.still _ (by omega) t).1.trans (p.still i s b).1.symm
      obtain ⟨up,dn⟩ := ih b
      have diff := d (i+1) t
      unfold aims
      by_cases same : y (i+1) = y i
      · rw [eq,same]
        exact ⟨up,dn⟩
      obtain ⟨l,q⟩ := my i t same
      have j := q.change
      have no := p.compatible q (g.before b) (mx.before b) mark s b q.read le_rfl
      have no' := q.compatible p (g.flip.before b) (my.before b) mark' q.read le_rfl s b
      unfold linked at no no'
      constructor
      · intro h
        have := up h
        by_contra rev
        exact no (by omega) h (by omega)
      · intro h
        have := dn h
        by_contra rev
        exact no' (by omega) (by omega) h
  exact side n p.read le_rfl

def current (x y : ℕ → ℤ) (X Y A : ℕ → Prop) (L n : ℕ) :=
  x (n+1) ≠ x n → ∃ r, Tilt x y X Y A L r n ∧ aims x y r n

/-- A linked pair of matched columns remains linked on every true read grid,
provided the pending orders satisfy the signed and readiness conditions. -/
theorem persistent (near : linked (x n) (y n)) (g : steady x y n)
    (mx : acts x y X Y A L n) (my : acts y x Y X B L n)
    (mark : ∀ i, X i → A i) (mark' : ∀ i, Y i → B i)
    (d : ∀ i, i ≤ n → x i ≠ y i)
    (left : current x y X Y A L n) (right : current y x Y X B L n) :
    linked (x (n+1)) (y (n+1)) := by
  by_cases eq : x (n+1) = x n
  · rw [eq]
    by_cases e : y (n+1) = y n
    · rwa [e]
    obtain ⟨l,q,w⟩ := right e
    have h := q.facing g.flip my mx mark' mark (fun i t => (d i t).symm) w
    have v := q.change
    unfold aims at h
    unfold linked at near ⊢
    omega
  obtain ⟨r,p,w⟩ := left eq
  have u := p.change
  by_cases e : y (n+1) = y n
  · have h := p.facing g mx my mark mark' d w
    unfold aims at h
    unfold linked at near ⊢
    omega
  obtain ⟨l,q,_⟩ := right e
  have v := q.change
  have h := p.compatible q g mx mark p.read le_rfl q.read le_rfl near
  have h' := q.compatible p g.flip my mark' q.read le_rfl p.read le_rfl (reverse_link near)
  unfold linked at near ⊢
  rcases u with u|u <;> rcases v with v|v
  · omega
  · exact False.elim (h (by omega) (by omega))
  · exact False.elim (h' (by omega) (by omega))
  · omega

end Seam

end
end Gacs.Paper.Seventeen
