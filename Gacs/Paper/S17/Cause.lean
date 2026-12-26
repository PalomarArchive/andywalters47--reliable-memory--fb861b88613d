module

public import Gacs.Paper.S17.Occupied

/-! Lemma 17.2 → §20.2. Trace the first member at a site,
even when the opposite donor supplied it before its turn.
A surviving end germ or arm may finish only outside the
young interval supplied by attribution. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground tested atCell)
open Gap15 (Fields Ingress producedAt holdsUntil Protocol Table near)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t b : Time}
    {z : Issuer s A.M} {f : Gap15.Fields A}

/-- A first entrance after Purge. Its date is the physical
switch, not a service counter or a prescribed order of repair. -/
structure Entrance (A : Scene s S D) (x : ℤ) (a b : Time) : Prop where
  later : a < b
  change : switch A.h x b
  new : member A x b
  old : ∀ v, a ≤ v → v < b → ¬member A x v

def young (A : Scene s S D) (x : ℤ) (a t : Time) :=
  ∀ v, a ≤ v → v ≤ t → ¬member A x v → (A.F (A.h x v)).kind.live →
    (A.F (A.h x v)).age.val < s.U-1

namespace Entrance
variable (e : Entrance A x a b)
include e

/-- The physical read producing the entrance must precede
the installation. Even a pre-Purge read was held through
the initial tested row. Hence an old finish is excluded. -/
theorem paid_origin (f₀ : Table A) (q : Ground A) (c : FrontTests A x a t)
    (k : b ≤ t) (y : young A x a t) :
    ∃ u j, u < b ∧ u+A.M.P.lower/4 ≤ b ∧ b < u+A.M.P.upper ∧ Ingress A x u b j := by
  have m : (atCell A ⟨x,b⟩).kind = .member := e.new
  have v : (atCell A ⟨x,b⟩).kind.live := by simp [m,Kind.live]
  have tests := c.test _ (Or.inl rfl) _ (e.later.trans_le le_self_add) k
  obtain ⟨d,start,db,_⟩ := prior q.regular.finite (zero_le.trans_lt e.later) e.change
  have old : A.M.L.present (A.h x d) := by
    rcases Fifteen.prior_live A q tests.1 v with ⟨g,_⟩|⟨i,h,i₀⟩
    · exact ((zero_le.trans_lt e.later).ne' g).elim
    have pred₀ : leftValue A.h x b (A.h x d) :=
      ⟨d,db.1,fun _ l₀ d₀ => throughout q.regular.right db l₀.le d₀⟩
    rwa [left_unique pred₀ h]
  obtain ⟨u,du,lag,age,eq,r⟩ := observation q.tests q.regular.right
    q.regular.finite start db old tests.2
  have ub : u < b := (lt_add_of_pos_right _ (by have := A.M.P.pos; positivity :
    0 < A.M.P.lower/4)).trans_le lag
  have held : holdsUntil A x u b :=
    fun _ i => (throughout q.regular.right db (du.le.trans i.1) i.2).trans eq.symm
  have ab := max_lt e.later ub
  have h := held _ ⟨le_max_right a u,ab⟩
  have n := e.old _ (le_max_left a u) ab
  have g := y _ (le_max_left a u) (ab.le.trans k) n
  unfold member at n
  rw [h] at n g
  have inactive : ¬(atCell A ⟨x,u⟩).kind.live := by
    intro z₀
    rcases f₀.switch _ _ (Table.vertical r z₀ v) with d₀|d₀
    · exact n (d₀.1.trans m)
    exact (g z₀).ne (Fifteen.finish_survives d₀ v).1
  have ri := f₀.inward r held inactive v (Or.inr m)
  obtain ⟨j,p⟩ := ri.resolve_left (by simp [m])
  exact ⟨u,j,ub,lag,age,p⟩

/-- Forget the lower time charge for the §17.2 receipt. -/
theorem origin (f₀ : Table A) (q : Ground A) (c : FrontTests A x a t)
    (k : b ≤ t) (y : young A x a t) :
    ∃ u j, u < b ∧ b < u+A.M.P.upper ∧ Ingress A x u b j := by
  obtain ⟨u,j,r,_,h,k⟩ := e.paid_origin f₀ q c k y
  exact ⟨u,j,r,h,k⟩

end Entrance

end
end Gacs.Paper.Seventeen
