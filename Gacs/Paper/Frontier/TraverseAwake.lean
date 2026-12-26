module

public import Gacs.Paper.Frontier.TraverseFront

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal Control
noncomputable section

namespace Traverse
open Control Stage
set_option maxHeartbeats 820000
variable {s : Level} {c : Ten.Input (S s)} {d : D s} {e : Edit s} {i : Bool}

theorem support (q : Seventeen.offer (read c) i) :
    ((c.side i).2.core.val.doomed = false ∨
      (c.side i).2.core.val.age.val ≤ s.U-2*s.Q) := by
  have a := q.1.2.2.2.2.2.1
  by_cases doom : (c.side i).2.core.val.doomed = false
  · exact .inl doom
  exact .inr (le_of_not_gt fun k => a ⟨Bool.eq_true_of_not_eq_false doom,k⟩)

theorem stopRoom (k : ℕ) (h : k ≤ Gap15.stopAt s) : k ≤ s.U-2*s.Q ∧ k+48 < s.U := by
  have f := (stages s).1
  have bound : s.stop+4*s.Q = s.U := rfl
  have l := h.trans (Gap15.stop_le s)
  omega

/-- A live activation has a fresh death clock and is either an
undoomed member or far from the age boundary. -/
theorem restart (w : Wake c e) (latent : c.center.2.kind = .latent)
    (on : e.kind.live) (wide : Gap15.funded s)
    (src : ∀ j, c.adjacent j = true → (c.side j).2.kind = .germ →
      (c.side j).2.repair.wish (!j) = .germ →
      (c.side j).2.core.val.age.val + 48 < s.U) :
    e.death = fresh p₁ ∧
      ((e.kind = .member ∧ e.core.val.doomed = false) ∨ e.core.val.age.val+48 < s.U) := by
  cases w with
  | start =>
    refine ⟨rfl,Or.inr ?_⟩
    change 0 + 48 < s.U
    have := (stages s).1
    unfold Level.U
    omega
  | hold => exact False.elim (on.2 latent)
  | gone => exact False.elim (on.1 rfl)
  | member j q _ _ =>
    refine ⟨rfl,?_⟩
    rcases support q with notDoomed|age
    · refine Or.inl ⟨rfl,?_⟩
      change (if Kind.member = Kind.member then (c.side j).2.core.val.doomed && _ else
        (c.side j).2.core.val.doomed) = false
      rw [ite_eq_left rfl,notDoomed,Bool.false_and]
    right
    change (c.side j).2.core.val.age.val+48 < s.U
    have := (stages s).1
    have : s.stop+4*s.Q = s.U := rfl
    omega
  | expand j _ _ _ q side _ _ =>
    refine ⟨rfl,Or.inr ?_⟩
    rcases q with ⟨_,v⟩|⟨g,_,v⟩
    · exact src j side v.1 v.2.1
    have lim := Gap15.receiving.cap wide (authorized c j g v latent)
    rw [Bool.not_not] at lim
    exact (stopRoom _ lim).2

theorem reserveStart (act : Follows c d) (latent : c.center.2.kind = .latent)
    (on : d.kind.live) (wide : Gap15.funded s)
    (src : ∀ j, c.adjacent j = true → (c.side j).2.kind = .germ →
      (c.side j).2.repair.wish (!j) = .germ →
      (c.side j).2.core.val.age.val + 48 < s.U) :
    Control.reserve d 48 := by
  have v := restart (change_latent _ act.clean latent) latent (act.kind ▸ on) wide src
  have h : d.core.val.toHead = (change c).core.val.toHead := act.head on.1
  have f : d.death = (change c).death := by
    obtain ⟨_,rfl⟩ := act.on on.1
    rw [put_death]
    rfl
  refine ⟨on,?_,?_⟩
  · rw [f,v.1]; decide
  rw [act.kind,show d.core.val.doomed = (change c).core.val.doomed from congrArg Head.doomed h,
    show d.core.val.age = (change c).core.val.age from congrArg Head.age h]
  exact v.2

end Traverse

end
end Gacs.Paper.Frontier
