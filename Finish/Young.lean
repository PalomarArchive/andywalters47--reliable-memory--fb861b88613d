module

public import Finish.Mark
public import Gacs.Paper.Gap15.ClockBodyDrift

/-! CLAUDE_1, 23 December 2026. §§13.6, 14.19, 17.2. A newborn takes a mark from its donor only before the end of
Growing, and in the last 7Q ages no mark is copied. So a member refilled less than sixty million dwells ago is not
marked above age U-2Q, whatever was damaged before. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

section
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {t u : Time} {r : Bool}

/-- A newborn member has a mark only at an age between the decision and the end of Growing. -/
theorem born_open (birth : Ingress A x u t r) (m : (atCell A ⟨x,t⟩).kind = .member)
    (mark : (atCell A ⟨x,t⟩).doomed = true) : (atCell A ⟨x,t⟩).age.val ≤ s.growing := by
  obtain ⟨_,_,_,_,eq⟩ := birth.explainsAt
  have kind := congrArg (fun c : Cell s => c.kind) eq
  have flag := congrArg (fun c : Cell s => c.doomed) eq
  have age := congrArg (fun c : Cell s => c.age) eq
  have general {x y : Cell s} {k : Kind} {i : Address s} (km : k = .member) (h : (animate x y k i).doomed = true) :
      y.age.val ≤ s.growing := by
    subst km; exact (animate_member _ _ h).2
  have old := general (kind.symm.trans m) (flag.symm.trans mark)
  change (atCell A ⟨x,t⟩).age = _ at age
  rw [age]
  exact old

end

namespace Stage
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {a b t u v w : Time} {r : Bool} {n : ℕ}

open Control in
/-- One call back above age U-6Q: the mark was there, and the age was at most one lower. -/
theorem mark_back_wide {i : Ten.Input (Control.S j.s)} {z : Control.D j.s} (f : Control.Follows i z)
    (m : i.center.2.kind = .member) (m' : z.kind = .member) (mark : z.core.val.doomed = true)
    (high : j.s.U-6*j.s.Q < z.core.val.age.val) :
    (Control.cells i).center.doomed = true ∧ z.core.val.age.val ≤ (Control.cells i).center.age.val+1 := by
  have live : i.center.2.kind.live := by rw [m]; trivial
  have next : z.kind.live := by rw [m']; trivial
  have eq := f.head next.1
  have close := ring_near (j.unit_on f m m')
  change z.core.val.age.val = (Control.cells i).center.age.val ∨
    z.core.val.age.val = (Control.cells i).center.age.val+1 ∨
    (Control.cells i).center.age.val = z.core.val.age.val+1 ∨
    ((Control.cells i).center.age.val+1 = j.s.U ∧ z.core.val.age.val = 0) ∨
    ((Control.cells i).center.age.val = 0 ∧ z.core.val.age.val+1 = j.s.U) at close
  have st := stages j.s
  have shape : j.s.U = j.s.stop+4*j.s.Q := rfl
  have shape' : j.s.stop = j.s.growing+9*j.s.Q := rfl
  have grow : j.s.process ≤ j.s.growing := Nat.le_add_right _ _
  rcases (f.survivor live next).2 with ⟨_,e⟩|⟨_,_,e⟩
  · rw [e] at eq
    have dd : z.core.val.doomed =
        if Control.decision i then i.center.2.result.doomed else Control.headDoom i :=
      congrArg Head.doomed eq
    by_cases zero : (Control.cells i).center.age.val = 0
    · exfalso
      have no : ¬Control.decision i := fun h => by have := h.1; omega
      rw [ite_eq_right no,Control.headDoom_zero i m zero] at dd
      exact Bool.noConfusion (dd.symm.trans mark)
    have no : ¬Control.decision i := fun h => by have := h.1; omega
    rw [ite_eq_right no] at dd
    exact ⟨(Control.late_retained i (by omega)).symm.trans (Control.headDoom_true i (dd.symm.trans mark)),
      by omega⟩
  rw [e] at eq
  have : z.core.val.age.val = 0 := congrArg (fun h => h.age.val) eq
  omega

/-- A mark above age U-2Q goes back along the run, with the age, for as long as the run is short. -/
theorem mark_along (run : MemberRun j.A x a b) (short : b ≤ a+((60000000:ℕ):Time)*j.s.high)
    (size : 100000000000 ≤ j.s.Q) (mark : (j.A.F (j.A.h x b)).doomed = true)
    (high : j.s.U-2*j.s.Q < (j.A.F (j.A.h x b)).age.val) :
    (j.A.F (j.A.h x a)).doomed = true ∧ j.s.U-3*j.s.Q < (j.A.F (j.A.h x a)).age.val := by
  have shape : j.s.U = j.s.stop+4*j.s.Q := rfl
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x run.first
  have ticks := j.grid_span run g short
  have all : ∀ c ≤ g.n, (j.A.F (j.h x (g.date (g.n-c)))).doomed = true ∧
      j.s.U-2*j.s.Q < (j.A.F (j.h x (g.date (g.n-c)))).age.val+c := by
    intro c
    induction c with
    | zero => intro _; rw [Nat.sub_zero,g.last]; exact ⟨mark,high⟩
    | succ c ih =>
      intro hc
      have prev := ih (by omega)
      obtain ⟨i,hi⟩ : ∃ i, g.n-(c+1) = i := ⟨_,rfl⟩
      rw [show g.n-c = i+1 by omega] at prev
      rw [hi]
      have ki : i < g.n := by omega
      by_cases change : j.h x (g.date (i+1)) = j.h x (g.date i)
      · rw [change] at prev
        exact ⟨prev.1,by omega⟩
      obtain ⟨y,called,eq⟩ := PairGrid.active (A:=j.A) g run ki change
      have came := run.live _ ⟨(g.point ki.le).1,(g.point ki.le).2.1⟩
      unfold member at came
      rw [←eq] at came
      have back := mark_back_wide (j.physical (atTime j.h y) x _ called.called) came
        (run.live _ ⟨(g.point ki).1,(g.point ki).2.1⟩) prev.1
        (show j.s.U-6*j.s.Q < (j.A.F (j.h x (g.date (i+1)))).age.val by have := prev.2; omega)
      change (j.A.F (j.A.h x y)).doomed = true ∧
        (j.A.F (j.h x (g.date (i+1)))).age.val ≤ (j.A.F (j.A.h x y)).age.val+1 at back
      rw [eq] at back
      refine ⟨back.1,?_⟩
      have up := back.2
      change _ ≤ (j.A.F (j.h x (g.date i))).age.val+1 at up
      omega
  have first := all g.n le_rfl
  rw [Nat.sub_self,g.first] at first
  have late := first.2
  exact ⟨first.1,by change _ < (j.A.F (j.h x a)).age.val; omega⟩

/-- **A refilled member is not marked above age U-2Q**, while it is young. -/
theorem refill_open (birth : Ingress j.A x u w r) (run : MemberRun j.A x w b)
    (short : b ≤ w+((60000000:ℕ):Time)*j.s.high) (size : 100000000000 ≤ j.s.Q)
    (mark : (j.A.F (j.A.h x b)).doomed = true) : ¬j.s.U-2*j.s.Q < (j.A.F (j.A.h x b)).age.val := by
  intro high
  have first := mark_along run short size mark high
  have young : (j.A.F (j.A.h x w)).age.val ≤ j.s.growing :=
    born_open birth (run.live w ⟨le_rfl,run.first⟩) first.1
  have shape : j.s.U = j.s.stop+4*j.s.Q := rfl
  have shape' : j.s.stop = j.s.growing+9*j.s.Q := rfl
  have late := first.2
  omega

end Stage
end
end Gacs.Paper.Frontier

#print axioms Gacs.Paper.Frontier.Stage.refill_open
