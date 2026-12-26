module

public import Gacs.Paper.Gap15.ClockMarkCount

/-! §16.4 → §20.2. A member marked above age U-2Q had the same mark 100 dwells before. No mark is set at such an
age, a mark is dropped at age 0, and n dwells hold at most 2n+2 switches. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {e : ℝ} {j : Stage p e} {o x : ℤ} {a b t u : Time} {i k n : ℕ}

namespace Stage
open Fifteen Gap15

open Control in
/-- One call back from a marked late member. -/
theorem mark_prior {i : Ten.Input (Control.S j.s)} {z : Control.D j.s} (f : Control.Follows i z)
    (m : i.center.2.kind = .member) (m' : z.kind = .member) (doom : z.core.val.doomed = true)
    (high : j.s.U-3*j.s.Q+1 < z.core.val.age.val) :
    (Control.cells i).center.doomed = true ∧
      z.core.val.age.val ≤ (Control.cells i).center.age.val+1 := by
  have live : i.center.2.kind.live := by rw [m]; trivial
  have next : z.kind.live := by rw [m']; trivial
  have eq := f.head next.1
  have st := stages j.s
  have shape : j.s.U = j.s.stop+4*j.s.Q := rfl
  rcases (f.survivor live next).2 with ⟨_,e⟩|⟨_,_,e⟩
  swap
  · rw [e] at eq
    have : z.core.val.age.val = 0 := congrArg (fun h => h.age.val) eq
    omega
  rw [e] at eq
  have dd : z.core.val.doomed =
      if Control.decision i then i.center.2.result.doomed else Control.headDoom i :=
    congrArg Head.doomed eq
  have old : z.core.val.age.val ≤ (Control.cells i).center.age.val+1 := by
    rcases ordinary_upper (j.unit_on f m m') with h|⟨zero,_⟩
    · exact h
    exfalso
    have zero' : (Control.cells i).center.age.val = 0 := zero
    have no : ¬Control.decision i := fun h => by
      have := h.1
      omega
    rw [ite_eq_right no,Control.headDoom_zero i m zero'] at dd
    exact Bool.noConfusion (dd.symm.trans doom)
  have no : ¬Control.decision i := fun h => by
    have := h.1
    omega
  rw [ite_eq_right no] at dd
  exact ⟨(Control.end_retained i (by omega)).symm.trans (Control.headDoom_true i (dd.symm.trans doom)),old⟩

/-- A late mark is at least 100 dwells old. -/
theorem mark_older (run : MemberRun j.A x a b) (near : b ≤ a+((100:ℕ):Time)*j.s.high)
    (doom : (j.A.F (j.h x b)).doomed = true) (high : j.s.U-2*j.s.Q < (j.A.F (j.h x b)).age.val) :
    (j.A.F (j.h x a)).doomed = true := by
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x run.first
  have cap := j.grid_span (n:=100) run g near
  have st := (stages j.s).1
  have shape : j.s.U = j.s.stop+4*j.s.Q := rfl
  have all : ∀ c ≤ g.n, (j.A.F (j.h x (g.date (g.n-c)))).doomed = true ∧
      j.s.U-2*j.s.Q < (j.A.F (j.h x (g.date (g.n-c)))).age.val+c := by
    intro c
    induction c with
    | zero => intro _; rw [Nat.sub_zero,g.last]; exact ⟨doom,high⟩
    | succ c ih =>
      intro hc
      have prev := ih (by omega)
      obtain ⟨i,hi⟩ : ∃ i, g.n-(c+1) = i := ⟨_,rfl⟩
      have hs : g.n-c = i+1 := by omega
      rw [hs] at prev
      rw [hi]
      have ki : i < g.n := by omega
      by_cases change : j.h x (g.date (i+1)) = j.h x (g.date i)
      · rw [change] at prev
        exact ⟨prev.1,by omega⟩
      obtain ⟨w,called,eq⟩ := PairGrid.active (A:=j.A) g run ki change
      have di : g.date i ∈ Set.Icc a b := ⟨(g.point ki.le).1,(g.point ki.le).2.1⟩
      have came := run.live _ di
      unfold member at came
      rw [←eq] at came
      have far : j.s.U-3*j.s.Q+1 < (j.A.F (j.h x (g.date (i+1)))).age.val := by omega
      have back := mark_prior (j.physical (atTime j.h w) x _ called.called) came
        (run.live _ ⟨(g.point ki).1,(g.point ki).2.1⟩) prev.1 far
      change (j.A.F (j.A.h x w)).doomed = true ∧ (j.A.F (j.h x (g.date (i+1)))).age.val ≤
        (j.A.F (j.A.h x w)).age.val+1 at back
      rw [eq] at back
      change (j.A.F (j.h x (g.date i))).doomed = true ∧ (j.A.F (j.h x (g.date (i+1)))).age.val ≤
        (j.A.F (j.h x (g.date i))).age.val+1 at back
      exact ⟨back.1,by omega⟩
  have := all g.n le_rfl
  rw [Nat.sub_self,g.first] at this
  exact this.1

/-- A row marked above age U-2Q at the end of a strip was marked in all of the last 100 dwells. -/
theorem RimStrip.marked (s₀ : j.RimStrip o a b i) (warm : a+2817*j.s.high < b)
    (all : ∀ n < j.s.Q, (stateRow j.r j.h o b n).doomed = true ∧
      j.s.U-2*j.s.Q < (stateRow j.r j.h o b n).age.val)
    (ub : u ≤ b) (near : b < u+100*j.s.high) (on : n < j.s.Q) : (stateRow j.r j.h o u n).doomed = true := by
  have late : a+j.s.high < u := by
    refine lt_of_add_lt_add_right (a:=100*j.s.high) (lt_of_le_of_lt ?_ (warm.trans near))
    rw [add_assoc,show j.s.high+100*j.s.high = 101*j.s.high by ring]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
  have run : MemberRun j.A (Nineteen.place j.s o n) u b :=
    ⟨j.ground,ub,fun w h => ((s₀.rows w ⟨(le_self_add.trans late.le).trans h.1,h.2⟩).2.2 n on).2,
      fun w h => s₀.dry _ (j.rim_self on) w (late.trans_le h.1) h.2⟩
  exact mark_older run (by exact_mod_cast near.le) (all n on).1 (all n on).2

end Stage
end
end Gacs.Paper.Frontier
