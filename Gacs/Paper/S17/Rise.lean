module

public import Gacs.Paper.S17.Dark
public import Gacs.Paper.Gap15.Approval

/-! Lemma 17.2 → 20.2. Locate the actual 14.20 write on
the receiving column. In particular the read may predate the
clock that began service. Only one upper period of additional
recipient service suffices. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground tested atCell)
open Gap15 (Fields Ingress producedAt holdsUntil Table)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t b : Time}
    {j c : Bool} {z : Issuer s A.M} {p : Portal s A.M}

structure Ready (A : Scene s S D) (p : Portal s A.M)
    (z : Issuer s A.M) (c : Bool) (x : ℤ) (j : Bool) (a t : Time) : Prop where
  ground : Ground A
  run : Approach z p A.h c x j a t
  kind : ∀ v, (p.repair v).kind = (A.F v).kind
  initial : (A.F (A.h x a)).kind ≠ .member
  warm : ∀ u, u ≤ t → a < u+A.M.P.upper → awaiting p (A.h x u) →
    (p.repair (A.h x u)).kind.live → actionAt p A.h x u
  tests : ∀ b, a < b → b ≤ t → tested A ⟨x,b⟩

/-- A weak active recipient can only reach Member from latent,
even if a competing arm would otherwise be ready to lift. -/
theorem by_passive {M : Ten.Rob S D} {p : Portal s M} {h : History ℤ S}
    {u : Time} (w : awaiting p (h x u)) (r : actionAt p h x u)
    (m : (p.repair (h x b)).kind = .member)
    (y : Ten.produced M.L M.Tr (Ten.neighborhood M.L M.B (atTime h u) x) (h x b)) :
    (p.repair (h x u)).kind = .latent := by
  obtain ⟨i,c,d⟩ := r
  rw [←p.kind, d _ y] at m
  have q := exitKind (localView p h x u) i (p.station (h x u)) c
    (p.kind _) ((p.visible _).mp w.1) (by rw [p.kind]; exact w.2)
    (fun e => e.2 m)
  have o := q.resolve_right (by rintro ⟨x₀,_⟩; rw [m] at x₀; contradiction)
  exact ((reviver_iff _ _ _).mp o.2).2.1

namespace Ready
variable (w : Ready A p z c x j a t)
include w

/-- The first occupancy as a member comes with a physical
input read, a held predecessor interval, and an actual parent.
Birth into a live state and vertical collateral promotion are
both excluded. -/
theorem rise (f : Table A) (l : a+1823*A.M.P.upper ≤ t) :
    ∃ b, a < b ∧ b ≤ t ∧ switch A.h x b ∧ (atCell A ⟨x,b⟩).kind = .member ∧
      ∃ u i, u+A.M.P.lower/4 ≤ b ∧ b < u+A.M.P.upper ∧ Ingress A x u b i := by
  obtain ⟨b,q,s₀,g,m,o⟩ := w.run.first_member l (by rw [w.kind]; exact w.initial)
  have h₀ : (atCell A ⟨x,b⟩).kind = .member := (w.kind _).symm.trans m
  have live : (atCell A ⟨x,b⟩).kind.live := by simp [h₀,Kind.live]
  obtain ⟨c,start,cb,_⟩ := prior w.ground.regular.finite (zero_le.trans_lt q) g
  have old : A.M.L.present (A.h x c) := by
    rcases Fifteen.prior_live A w.ground (w.tests b q s₀) live with ⟨e,_⟩|⟨y,d,y₀⟩
    · exact ((zero_le.trans_lt q).ne' e).elim
    have prior' : leftValue A.h x b (A.h x c) :=
      ⟨c,cb.1,fun _ l₀ d₀ => throughout w.ground.regular.right cb l₀.le d₀⟩
    rwa [left_unique prior' d]
  obtain ⟨u,cu,lag,age,eq,r⟩ := observation w.ground.tests w.ground.regular.right
    w.ground.regular.finite start cb old (w.run.clear b q.le s₀)
  have ub : u < b := (lt_add_of_pos_right _ (by have := A.M.P.pos; positivity :
    0 < A.M.P.lower/4)).trans_le lag
  have held : holdsUntil A x u b :=
    fun _ i => (throughout w.ground.regular.right cb (cu.le.trans i.1) i.2).trans eq.symm
  have pending₀ : awaiting p (A.h x u) := by
    refine ⟨eq.symm ▸ old,?_⟩
    rcases le_or_gt a u with v|v
    · exact o u v ub
    rw [←held _ ⟨v.le,q⟩,w.kind]
    exact w.initial
  have latent : (p.repair (A.h x u)).kind = .latent := by
    by_contra off
    apply off
    apply by_passive pending₀ _ m r
    exact w.warm _ (ub.le.trans s₀) (q.trans age) pending₀
      ⟨by rw [← p.kind]; exact (p.visible _).mp pending₀.1,off⟩
  rw [w.kind] at latent
  have inactive : ¬(atCell A ⟨x,u⟩).kind.live := fun e => e.2 latent
  have ri := f.inward r held inactive live (Or.inr h₀)
  obtain ⟨i,h₁⟩ := ri.resolve_left (by simp [h₀])
  exact ⟨b,q,s₀,g,h₀,u,i,lag,age,h₁⟩
end Ready

end
end Gacs.Paper.Seventeen
