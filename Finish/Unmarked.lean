module

public import Finish.Young
public import Finish.Sweep
public import Gacs.Paper.S17.LossChoice

/-! CLAUDE_1, 23 December 2026. §§17.2, 20.2. With no mark copied from a neighbour, a mark past the decision comes from
that decision. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {a b : Time}

open Control in
/-- One call: a mark past the decision was there before, or came from the decision itself. -/
theorem mark_source {i : Ten.Input (Control.S j.s)} {z : Control.D j.s} (f : Control.Follows i z)
    (m : i.center.2.kind = .member) (m' : z.kind = .member) (mark : z.core.val.doomed = true)
    (high : j.s.process < z.core.val.age.val) :
    ((Control.cells i).center.age.val = j.s.process ∧ i.center.2.result.doomed = true) ∨
      (j.s.process < (Control.cells i).center.age.val ∧ (Control.cells i).center.doomed = true) := by
  have live : i.center.2.kind.live := by rw [m]; trivial
  have next : z.kind.live := by rw [m']; trivial
  have eq := f.head next.1
  have close := ring_near (j.unit_on f m m')
  change z.core.val.age.val = (Control.cells i).center.age.val ∨
    z.core.val.age.val = (Control.cells i).center.age.val+1 ∨
    (Control.cells i).center.age.val = z.core.val.age.val+1 ∨
    ((Control.cells i).center.age.val+1 = j.s.U ∧ z.core.val.age.val = 0) ∨
    ((Control.cells i).center.age.val = 0 ∧ z.core.val.age.val+1 = j.s.U) at close
  have dates := decision_room j.s
  rcases (f.survivor live next).2 with ⟨_,e⟩|⟨_,_,e⟩
  · rw [e] at eq
    have dd : z.core.val.doomed =
        if Control.decision i then i.center.2.result.doomed else Control.headDoom i :=
      congrArg Head.doomed eq
    by_cases now : Control.decision i
    · rw [ite_eq_left now] at dd
      exact .inl ⟨now.1,dd.symm.trans mark⟩
    rw [ite_eq_right now] at dd
    have hot := dd.symm.trans mark
    have nonzero : (Control.cells i).center.age.val ≠ 0 := fun zero =>
      Bool.false_ne_true ((Control.headDoom_zero i m zero).symm.trans hot)
    have off : (Control.cells i).center.age.val ≠ j.s.process := fun h => now ⟨h,fun cut => by
      have : (Control.cells i).center.age.val = j.s.U-1 := cut
      omega,m⟩
    exact .inr ⟨by omega,(Control.still_retained i).symm.trans (Control.headDoom_true i hot)⟩
  rw [e] at eq
  have : z.core.val.age.val = 0 := congrArg (fun h => h.age.val) eq
  omega

/-- A member that was before its decision, and whose decisions gave no mark, has no mark after one. -/
theorem unmarked_after (run : MemberRun j.A x a b) (young : (j.data x a).core.val.age.val ≤ j.s.process)
    (vote : ∀ w ∈ Set.Icc a b, (j.data x w).core.val.age.val = j.s.process → (j.data x w).result.doomed = false)
    (old : j.s.process < (j.data x b).core.val.age.val) : (j.data x b).core.val.doomed = false := by
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x run.first
  have all : ∀ c ≤ g.n, j.s.process < (j.data x (g.date c)).core.val.age.val →
      (j.data x (g.date c)).core.val.doomed = false := by
    intro c
    induction c with
    | zero => intro _ h; rw [g.first] at h; omega
    | succ c ih =>
      intro hc h
      have prev := ih (by omega)
      by_cases change : j.h x (g.date (c+1)) = j.h x (g.date c)
      · unfold Stage.data at h prev ⊢
        rw [change] at h ⊢
        exact prev h
      obtain ⟨y,called,eq⟩ := PairGrid.active (A:=j.A) g run (show c < g.n by omega) change
      have here : g.date c ∈ Set.Icc a b := ⟨(g.point (by omega)).1,(g.point (by omega)).2.1⟩
      have came := run.live _ here
      unfold member at came
      rw [←eq] at came
      by_contra mark
      have src := j.mark_source (j.physical (atTime j.h y) x _ called.called) came
        (run.live _ ⟨(g.point hc).1,(g.point hc).2.1⟩) (Bool.eq_true_of_not_eq_false mark) h
      change ((j.data x y).core.val.age.val = j.s.process ∧ (j.data x y).result.doomed = true) ∨
        (j.s.process < (j.data x y).core.val.age.val ∧ (j.data x y).core.val.doomed = true) at src
      have same : j.data x y = j.data x (g.date c) := congrArg (fun q => (j.cell q).2) eq
      rw [same] at src
      rcases src with ⟨now,bad⟩|⟨past,bad⟩
      · exact Bool.false_ne_true ((vote _ here now).symm.trans bad)
      exact Bool.false_ne_true ((prev past).symm.trans bad)
  have fin := all g.n le_rfl
  rw [g.last] at fin
  exact fin old

end
end Gacs.Paper.Frontier.Stage

#print axioms Gacs.Paper.Frontier.Stage.unmarked_after
