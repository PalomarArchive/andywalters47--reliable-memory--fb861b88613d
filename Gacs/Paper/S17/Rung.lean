module

public import Gacs.Paper.S17.Durable

/-! Lemma 17.2(1) → §20.2. Keep the final registered
transition in a short rollback, including the case where
the actual read predated the requested interval. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene atCell)
open Gap15 (holdsUntil producedAt)
variable {s : Level} {S D : Type} {A : Scene s S D} {I : Set ℤ} {x : ℤ}
    {a T t u v z : Time} {f : Gap15.Fields A} {n : ℕ}

/-- The actual transition with its held input and output.
The left end of the requested interval need not be a switch. -/
structure Rung (A : Scene s S D) (x : ℤ) (u v z t : Time) : Prop where
  later : u < z
  stop : z ≤ t
  shot : v+A.M.P.lower/4 ≤ z
  before : v < z
  paid : z < v+A.M.P.upper
  held : holdsUntil A x v z
  make : producedAt A x v z
  showAt : ∀ i, z ≤ i → i ≤ t → A.h x i = A.h x z

namespace Scan
variable (b : Scan f I a T)
include b

/-- A previously observed switch forces an actual
last switch after that date, and hence a legal read. -/
theorem rung (o : Detached A I a ⟨x,t⟩) (h : a ≤ u) (_l : u ≤ t) (d : t ≤ T)
    (run : ∃ i, u < i ∧ i ≤ t ∧ switch A.h x i) : ∃ v z, Rung A x u v z t := by
  obtain ⟨z,k,w,e,last₀⟩ := latest b.ground.regular.right b.ground.regular.finite x t
  obtain ⟨y,g,p,y₀⟩ := run
  have q := g.trans_le (last₀ _ p y₀)
  have pos := zero_le.trans_lt q
  obtain ⟨m,j,r,_⟩ := prior b.ground.regular.finite pos w
  obtain ⟨test,c⟩ := b.survey x o.here z (h.trans q.le) (k.trans d)
  have live : (atCell A ⟨x,z⟩).kind.live := by
    unfold atCell; simp only [←e]; exact o.live
  have old : A.M.L.present (A.h x m) := by
    rcases Fifteen.prior_live A b.ground test live with ⟨v,_⟩|⟨_,u₀,p₀⟩
    · exact (pos.ne' v).elim
    have r₀ : leftValue A.h x z (A.h x m) :=
      ⟨m,r.1,fun _ l₀ e₀ => throughout b.ground.regular.right r l₀.le e₀⟩
    rwa [left_unique r₀ u₀]
  obtain ⟨v,mv,lag,age,eq,res⟩ := observation b.ground.tests b.ground.regular.right
    b.ground.regular.finite j r old c
  have early : v < z := (lt_add_of_pos_right _ (by have := A.M.P.pos; positivity :
    0 < A.M.P.lower/4)).trans_le lag
  refine ⟨v,z,q,k,lag,early,age,?_,res,?_⟩
  · exact fun _ m₀ => (throughout b.ground.regular.right r (mv.le.trans m₀.1) m₀.2).trans eq.symm
  intro i g₀ k₀
  by_contra drop
  obtain ⟨d₀,w₀,w₁,m₀⟩ := change_between b.ground.regular.right g₀ drop
  exact w₀.not_ge (last₀ d₀ (w₁.trans k₀) m₀)

/-- One step of vertical rollback. A detached old occupant
was already live under this write. Its successor path
persists down to the later of the old read and the requested date. -/
theorem preceding (o : Detached A I a ⟨x,t⟩) (h : a+46*A.M.P.upper ≤ u)
    (d : t ≤ T) (p : Rung A x u v z t) (k : n ≤ 40000)
    (y : durable (atCell A ⟨x,t⟩) n) :
    Detached A I a ⟨x,max u v⟩ ∧
    index (atCell A ⟨x,max u v⟩).toHead = index (atCell A ⟨x,t⟩).toHead ∧
    durable (atCell A ⟨x,max u v⟩) (n+1) := by
  have ub := le_self_add.trans h
  have early := max_lt p.later p.before
  have same : atCell A ⟨x,t⟩ = atCell A ⟨x,z⟩ := by
    unfold atCell
    simp only [p.showAt t p.stop le_rfl]
  have steady : ∀ i, z ≤ i → i ≤ t → (atCell A ⟨x,i⟩).kind.live := by
    intro i g l
    have m := o.live
    rw [same] at m
    unfold atCell; simp only [p.showAt i g l]; exact m
  have top : Upright A x z t := ⟨b.ground,steady,
    fun _ r q => (b.survey _ o.here _ ((ub.trans p.later.le).trans r) (q.trans d)).2⟩
  have g := o.back (ub.trans p.later.le) (steady z le_rfl p.stop) (top.path p.stop)
  rw [same] at y ⊢
  have m := b.no_birth g y k (h.trans_lt p.later) (p.stop.trans d)
    p.make p.held p.before.le p.paid
  have root : ∀ i, max u v ≤ i → i < z → atCell A ⟨x,i⟩ = atCell A ⟨x,v⟩ := by
    intro i i₀ i₁
    unfold atCell
    simp only [p.held i ⟨(le_max_right _ _).trans i₀,i₁⟩]
  have low : Upright A x (max u v) z := by
    refine ⟨b.ground,?_,fun _ r q => (b.survey _ o.here _
      (ub.trans ((le_max_left _ _).trans r)) (q.trans (p.stop.trans d))).2⟩
    intro i r q
    rcases q.eq_or_lt with r₀|r₀
    · subst i; exact g.live
    rwa [root _ r r₀]
  refine ⟨g.back (ub.trans (le_max_left _ _)) (low.live _ le_rfl early.le)
    (low.path early.le),?_⟩
  rw [root _ le_rfl early]
  exact b.retain g.live m y p.make

end Scan

end
end Gacs.Paper.Seventeen
