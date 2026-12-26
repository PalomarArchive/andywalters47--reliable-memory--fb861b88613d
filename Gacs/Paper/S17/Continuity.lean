module

public import Gacs.Paper.S17.Lineage

/-! Lemma 17.2(1) → §20.2. Join genuine uninterrupted
portions of a column through all of its physical switches,
preserving the definition of successor under 15.1. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell vertical)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ}
    {a b t u : Time}

/-- An uninterrupted live column on the tested interval.
Every switch remains subject to the actual transition rules. -/
structure Upright (A : Scene s S D) (x : ℤ) (a b : Time) : Prop where
  ground : Ground A
  live : ∀ u, a ≤ u → u ≤ b → (atCell A ⟨x,u⟩).kind.live
  tests : ∀ u, a ≤ u → u ≤ b → guard A.M A.h x u true

namespace Upright
variable (p : Upright A x a b)
include p

/-- A vertical stretch without intermediate switches has
one 15.1 link, or no links for equal endpoints. -/
theorem single (l : a ≤ u) (k : u ≤ t) (e : t ≤ b)
    (g : ∀ v, u < v → v < t → ¬switch A.h x v) :
    reachesPoint A ⟨x,u⟩ ⟨x,t⟩ := by
  rcases k.eq_or_lt with r|r
  · subst t; exact reachesPoint.here _ _
  have z : vertical A ⟨x,u⟩ ⟨x,t⟩ := by
    refine ⟨rfl,r,p.live _ l (k.trans e),?_,fun v h => g v h.1 h.2⟩
    intro i d v y bad
    have guard₀ := p.tests v (l.trans y.1) (y.2.trans e)
    have h := A.M.P.pos.trans_le A.M.P.ordered
    apply guard₀ v le_rfl le_self_add v ⟨lt_add_of_pos_right _ (by positivity),le_self_add⟩
    exact ⟨i,Ten.in_I.mpr (by simp [body] at d; simp; omega),bad⟩
  exact ⟨_,.step (Or.inl z) (.nil _)⟩

/-- Reach an actual later switch, including every previous
switch as a vertex, by induction over the finite history. -/
theorem to_switch (t : Time) (l : a ≤ t) (k : t ≤ b) (g : switch A.h x t) :
    reachesPoint A ⟨x,a⟩ ⟨x,t⟩ := by
  rcases l.eq_or_lt with y|y
  · rw [y]; exact reachesPoint.here _ _
  obtain ⟨v,w,z,_⟩ := prior p.ground.regular.finite (zero_le.trans_lt y) g
  rcases le_total v a with d|d
  · exact p.single le_rfl l k (fun i e h r => h.not_ge (z.2.2 i (d.trans_lt e) r))
  exact (to_switch v d (z.1.le.trans k) w).then_step
    (p.single d z.1.le k (fun i e h r => h.not_ge (z.2.2 i e r)))
termination_by (p.ground.regular.finite x t).toFinset.card
decreasing_by
  apply Finset.card_lt_card
  refine ⟨fun i h => ?_,?_⟩
  · rw [Set.Finite.mem_toFinset] at h ⊢
    exact ⟨h.1.trans z.1.le,h.2⟩
  intro y₀
  have j := y₀ ((p.ground.regular.finite x t).mem_toFinset.mpr
    (show t ≤ t ∧ switch A.h x t from ⟨le_rfl,g⟩))
  exact z.1.not_ge (((p.ground.regular.finite x v).mem_toFinset.mp j).1)

/-- A live tested column carries a path to its final date,
even when that date is not itself a switch. -/
theorem path (e : a ≤ b) : reachesPoint A ⟨x,a⟩ ⟨x,b⟩ := by
  obtain ⟨v,k,z,_,last₀⟩ := latest p.ground.regular.right p.ground.regular.finite x b
  rcases le_total v a with d|d
  · exact p.single le_rfl e le_rfl (fun i l r f => (d.trans_lt l).not_ge (last₀ i r.le f))
  exact (p.to_switch v d k z).then_step
    (p.single d k le_rfl (fun i l r f => l.not_ge (last₀ i r.le f)))
end Upright

end
end Gacs.Paper.Seventeen
