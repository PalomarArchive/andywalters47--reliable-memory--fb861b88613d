module

public import Gacs.Paper.Frontier.TraverseStill

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal Control
noncomputable section

namespace Traverse
open Control Stage
set_option maxHeartbeats 820000
variable {s : Level} {c : Ten.Input (S s)} {d : D s} {e : Edit s} {i : Bool}

/-- Every read whose input and output are both dormant must have
a genuine order. An unaligned order is included, even before the
independent raw request has finished counting down. -/
def demand (c : Ten.Input (S s)) (i : Bool) :=
  Seventeen.offer (read c) i ∨ gOrder c i ∨ ∃ g, extRequest c i g

theorem held (act : Follows c d) (l : c.center.2.kind = .latent) (h : d.kind = .latent) :
    ∃ i, demand c i := by
  by_contra! no
  have m (i) : ¬Seventeen.offer (read c) i := fun q => no i (.inl q)
  have f (i) : ¬gOrder c i := fun q => no i (.inr (.inl q))
  have e (i g) : ¬dueExt c i g := fun q => no i (.inr (.inr ⟨g,q.1⟩))
  have w : ¬(c.center.2.death.dying = true ∧ ∃ j g, extRequest c j g) := by
    rintro ⟨_,j,g,o⟩
    exact no j (.inr (.inr ⟨g,o⟩))
  have base : prefer c = germStart c := by
    have quiet : other c = plainOther c :=
      other_quiet c fun j g q => no j (.inr (.inr ⟨g,q⟩))
    simp only [prefer,dite_eq_right (m _),quiet,plainOther,ite_eq_right (e _ _),ite_eq_right w,
      f,false_and,ite_false]
  have k := act.kind.symm.trans h
  rw [change,ite_eq_right (by simp [l]),ite_eq_left l,dormant,base,
    ite_eq_right (by exact (by decide : Kind.germ ≠ .vac))] at k
  exact Kind.noConfusion (show Kind.germ = .latent from k)

theorem real (clean : Pure c) (order : demand c i) :
    (c.side i).2.kind.live := by
  rcases order with m|g|⟨k,r⟩
  · have eq : (c.side i).2.kind = .member := m.1.1
    simp [eq,Kind.live]
  · have eq : (c.side i).2.kind = .germ := g.1
    simp [eq,Kind.live]
  by_contra off
  have h : (c.side i).2.repair.wish (!i) = Fourteen.ext k (!i) := r.2.2.2.1
  rw [clean i off] at h
  cases k <;> exact Kind.noConfusion h

def safeAge (d : D s) :=
  (d.kind = .member ∧ d.core.val.doomed = false) ∨ d.core.val.age.val ≤ s.U-2*s.Q

theorem shoulder (clean : Pure c) (wide : Gap15.funded s) (order : demand c i)
    (germ : (c.side i).2.kind = .germ → (c.side i).2.repair.wish (!i) = .germ →
      (c.side i).2.core.val.age.val ≤ s.U-2*s.Q) :
    (c.side i).2.kind.live ∧ (c.side i).2.death.dying = false ∧ safeAge (c.side i).2 := by
  refine ⟨real clean order,?_⟩
  rcases order with q|g|⟨b,r⟩
  · exact ⟨q.1.2.2.2.2.2.2.1,(support q).imp_left (fun e => ⟨q.1.1,e⟩)⟩
  · exact ⟨g.2.2.1.1,Or.inr (germ g.1 g.2.1)⟩
  refine ⟨r.2.2.2.2.1.1,Or.inr (stopRoom _ ?_).1⟩
  have t := r.2.1
  cases b
  · exact (show extension s (c.side i).2.core.val.age.val from t).2.trans wide.retrieved
  exact t.2.1

theorem solid {v : D s} (q : v.kind.live ∧ v.death.dying = false ∧ safeAge v) :
    Control.reserve v 48 := by
  have sz := (stages s).1
  have m : s.stop+4*s.Q = s.U := rfl
  refine ⟨q.1,?_,q.2.2.imp_right (fun h => by omega)⟩
  simp [Fourteen.left,q.2.1,p₁,p₀]; omega

end Traverse

end
end Gacs.Paper.Frontier
