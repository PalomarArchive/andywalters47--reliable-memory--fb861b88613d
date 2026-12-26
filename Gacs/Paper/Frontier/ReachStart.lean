module

public import Gacs.Paper.Frontier.ReachGoal

/-! Contact for §21.5. Only an actual germ order can pass an age to a new germ. -/

@[expose] public section

namespace Gacs.Paper.Control
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen
open Ten (Input)
open scoped ENNReal
variable {s : Level} {i : Input (S s)} {d : D s}
theorem directedAge {e : Edit s} (w : Wake i e)
    (h : firstRead i.center.2) (g : e.kind = .germ)
    (src : ∀ j, i.adjacent j = true → (i.side j).2.kind = .germ →
      (i.side j).2.repair.wish (!j) = .germ →
      (i.side j).2.core.val.age.val + 48 < s.U) :
    e.death = fresh p₁ ∧ e.core.val.age.val + 48 < s.U := by
  cases w with
  | start =>
    refine ⟨rfl,?_⟩
    change 0+48 < s.U
    have := (stages s).1
    unfold Level.U
    omega
  | hold => exact False.elim (Kind.noConfusion (h.1.symm.trans g))
  | gone => exact False.elim (Kind.noConfusion (show Kind.vac = .germ from g))
  | member => exact False.elim (Kind.noConfusion (show Kind.member = .germ from g))
  | expand j _ _ _ q side _ _ =>
    rcases q with ⟨_,v⟩|⟨t,_,v⟩
    · exact ⟨rfl,src j side v.1 v.2.1⟩
    exact False.elim (h.2.2 j t v.2)

/-- On its first true update the aligned child is visible
and has at least 48 calls before any possible live loss. -/
theorem Follows.directedStart (a : Follows i d) (h : firstRead i.center.2)
    (src : ∀ j, i.adjacent j = true → (i.side j).2.kind = .germ →
      (i.side j).2.repair.wish (!j) = .germ →
      (i.side j).2.core.val.age.val + 48 < s.U) :
    reserve d 48 ∧ d.kind = .germ := by
  have g : d.kind = .germ := a.kind.trans (instant h)
  have l : d.kind.live := by simp [g,Kind.live]
  obtain ⟨t,b⟩ := directedAge (change_latent _ a.clean h.1) h (instant h) src
  have p : d.core.val.toHead = (change i).core.val.toHead := a.head l.1
  have eq : d.death = (change i).death := by
    obtain ⟨x,rfl⟩ := a.on l.1
    rw [put_death]
    rfl
  refine ⟨⟨l,?_,Or.inr ?_⟩,g⟩
  · rw [eq,t]; decide
  rw [show d.core.val.age = (change i).core.val.age from congrArg Head.age p]
  exact b


end Gacs.Paper.Control
