module

public import Finish.Unmarked

/-! CLAUDE_1, 23 December 2026. §§17.2, 20.2. A living column gets a mark only from its own decision, at every age,
the turnover included. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {a b : Time}

open Control in
/-- One call at any age: a mark was there before, or came from the decision itself. -/
theorem mark_before {i : Ten.Input (Control.S j.s)} {z : Control.D j.s} (f : Control.Follows i z)
    (m : i.center.2.kind = .member) (m' : z.kind = .member) (mark : z.core.val.doomed = true) :
    ((Control.cells i).center.age.val = j.s.process ∧ i.center.2.result.doomed = true) ∨
      (Control.cells i).center.doomed = true := by
  have live : i.center.2.kind.live := by rw [m]; trivial
  have next : z.kind.live := by rw [m']; trivial
  have eq := f.head next.1
  rcases (f.survivor live next).2 with ⟨_,e⟩|⟨_,_,e⟩
  · rw [e] at eq
    have dd : z.core.val.doomed =
        if Control.decision i then i.center.2.result.doomed else Control.headDoom i :=
      congrArg Head.doomed eq
    by_cases now : Control.decision i
    · rw [ite_eq_left now] at dd
      exact .inl ⟨now.1,dd.symm.trans mark⟩
    rw [ite_eq_right now] at dd
    exact .inr ((Control.still_retained i).symm.trans (Control.headDoom_true i (dd.symm.trans mark)))
  rw [e] at eq
  have dd : z.core.val.doomed = (Control.cells i).center.doomed := by
    have h := congrArg Head.doomed eq
    exact h
  exact .inr (dd.symm.trans mark)

/-- An unmarked member whose decisions give no mark stays unmarked. -/
theorem stays_unmarked (run : MemberRun j.A x a b) (start : (j.data x a).core.val.doomed = false)
    (vote : ∀ w ∈ Set.Icc a b, (j.data x w).core.val.age.val = j.s.process → (j.data x w).result.doomed = false) :
    (j.data x b).core.val.doomed = false := by
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x run.first
  have all : ∀ c ≤ g.n, (j.data x (g.date c)).core.val.doomed = false := by
    intro c
    induction c with
    | zero => intro _; rw [g.first]; exact start
    | succ c ih =>
      intro hc
      have prev := ih (by omega)
      by_cases change : j.h x (g.date (c+1)) = j.h x (g.date c)
      · unfold Stage.data at prev ⊢
        rw [change]
        exact prev
      obtain ⟨y,called,eq⟩ := PairGrid.active (A:=j.A) g run (show c < g.n by omega) change
      have here : g.date c ∈ Set.Icc a b := ⟨(g.point (by omega)).1,(g.point (by omega)).2.1⟩
      have came := run.live _ here
      unfold member at came
      rw [←eq] at came
      by_contra mark
      have src := j.mark_before (j.physical (atTime j.h y) x _ called.called) came
        (run.live _ ⟨(g.point hc).1,(g.point hc).2.1⟩) (Bool.eq_true_of_not_eq_false mark)
      change ((j.data x y).core.val.age.val = j.s.process ∧ (j.data x y).result.doomed = true) ∨
        (j.data x y).core.val.doomed = true at src
      have same : j.data x y = j.data x (g.date c) := congrArg (fun q => (j.cell q).2) eq
      rw [same] at src
      rcases src with ⟨now,bad⟩|bad
      · exact Bool.false_ne_true ((vote _ here now).symm.trans bad)
      exact Bool.false_ne_true (prev.symm.trans bad)
  have fin := all g.n le_rfl
  rwa [g.last] at fin

end
end Gacs.Paper.Frontier.Stage

#print axioms Gacs.Paper.Frontier.Stage.stays_unmarked
