module

public import Gacs.Paper.S17.Trials

/-! Lemma 17.2(3–5) → §20.2. Collapse a retreat of
members by charging the final loss of each distinct physical
site. The local repayment to the neighboring donor still has
to be supplied by 14.20–22 and the edge guards. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {i : ℕ}
    {a b d t v : Time} {W J : Finset ℕ}

/-- The first loss after v. A grant in this lifetime may
precede v, including one from an earlier attempt. -/
structure Loss (A : Scene s S D) (x : ℤ) (i : ℕ) (v d : Time) : Prop where
  lt : v < d
  change : switch A.h (baseAt A x i) d
  gone : ¬member A (baseAt A x i) d
  held : ∀ u, v ≤ u → u < d → member A (baseAt A x i) u

/-- For every loss, the original exposed site is spent
or a supporting neighbor on its same life is lost next.
No sequence of sites or bound on its length is assumed. -/
structure Returns (A : Scene s S D) (x : ℤ) (W J : Finset ℕ)
    (a b t : Time) : Prop where
  bounded : J.card ≤ 42
  region : ∀ i, i < s.Q → ∀ v d, b ≤ v → d ≤ t → Loss A x i v d → i ∈ J
  step : ∀ i ∈ J, ∀ v d, b ≤ v → d+300*A.M.P.upper ≤ t → Loss A x i v d →
    (i ∈ W ∧ holdsMember A x i a b) ∨
    ∃ j, j < s.Q ∧ (j+1 = i ∨ i+1 = j) ∧
      ∃ e, d < e ∧ e ≤ d+300*A.M.P.upper ∧ Loss A x j v e

def remainingSites (A : Scene s S D) (x : ℤ) (J : Finset ℕ) (v d : Time) :=
  J.filter (fun j => ∀ u, v ≤ u → u < d → member A (baseAt A x j) u)

/-- Between two successive losses the old payer disappears
from the intersection of the earlier member columns. -/
theorem shrink_stock (l : i ∈ J) (p : Loss A x i v d) (m : d < t) :
    (remainingSites A x J v t).card < (remainingSites A x J v d).card := by
  apply Finset.card_lt_card
  refine ⟨fun j h => ?_,?_⟩
  · obtain ⟨y,z⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨y,fun u k w => z u k (w.trans m)⟩
  intro h
  have f := h (Finset.mem_filter.mpr ⟨l,p.held⟩)
  exact p.gone ((Finset.mem_filter.mp f).2 _ p.lt.le m)

namespace Returns
variable (r : Returns A x W J a b t) (g : unspent A x W a b t) (l : a ≤ b)
include r g l

/-- A local retreat must consume an old holder in at most
one payment per available member. If no such loss occurred
the supposed first loss itself is impossible. -/
theorem no_fall (k : ℕ) (h : i ∈ J) (p : Loss A x i v d)
    (u : b ≤ v) (w : d+(k:Time)*(300*A.M.P.upper) ≤ t)
    (z : (remainingSites A x J v d).card ≤ k) : False := by
  induction k generalizing i d with
  | zero =>
    have y := Finset.card_pos.mpr (show (remainingSites A x J v d).Nonempty from
      ⟨i,Finset.mem_filter.mpr ⟨h,p.held⟩⟩)
    exact y.not_ge z
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_comm ((k:Time)*_),←add_assoc] at w
    have b₀ : d+300*A.M.P.upper ≤ t := le_self_add.trans w
    rcases r.step _ h v d u b₀ p with ⟨j,o⟩|⟨j,m,_,e,q,y,f⟩
    · exact p.gone (g _ j o _ (l.trans (u.trans p.lt.le)) (le_self_add.trans b₀))
    have n := shrink_stock h p q
    exact ih (r.region _ m _ _ u (y.trans b₀) f) f
      ((add_le_add_left y _).trans w) (by omega)

/-- The first 82,400 upper periods of an attempt with no
loss of an old holder have no member loss of any kind.
The remaining 12,600 periods pay for the full retreat. -/
theorem retained (o : Ground A) (q : b+95000*A.M.P.upper ≤ t)
    (j : i < s.Q) (e : b ≤ v) (m : member A (baseAt A x i) v)
    (k : v ≤ d) (z : d ≤ b+82400*A.M.P.upper) : member A (baseAt A x i) d := by
  by_contra y
  obtain ⟨c,h,a₀,s₀,p,w⟩ := firstExit o.regular.right o.regular.finite
    (P := fun v => (A.F v).kind = .member) k m y
  have f : Loss A x i v c := ⟨h,s₀,p,w⟩
  have q₀ : c+(42:Time)*(300*A.M.P.upper) ≤ t := by
    refine le_trans (add_le_add_left (a₀.trans z) _) (le_trans ?_ q)
    exact le_of_eq (by ring)
  exact r.no_fall g l 42 (r.region i j v c e (le_self_add.trans q₀) f) f e
    (by simpa using q₀)
    ((Finset.card_le_card (Finset.filter_subset _ J)).trans r.bounded)

end Returns

end
end Gacs.Paper.Seventeen

