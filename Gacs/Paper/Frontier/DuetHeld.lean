module

public import Gacs.Paper.Frontier.DuetBeat

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}

/-- For an intact rail only the local program instruction matters.
Both endpoints are the first calls to attain their ages. -/
theorem Column.keep {idx : ℕ} (c : Column e s i)
    (first : Beat e s i d u) (last : Beat e s i f v) (early : enter j.s ≤ d)
    (order : d ≤ f) (late : f < j.s.process) (low : idx < 60)
    (ops : ∀ z, d ≤ z → z < f → sets ((localVisit j.s i).compute (Live.clock j.s z)) idx .keep) :
    Serving.plane j e.x v i idx = Serving.plane j e.x u i idx := by
  have uv := first.before c early last.date (order.trans_eq last.age.symm)
  let A := Ribbon.receiver305 g
  let x := point j e.x i
  let read := Caller.Field.pin A j idx
  have small : idx < Live.Ribbon.count := low.trans_le (by decide)
  let run := c.run.1.during first.date.1 uv last.date.2.le
  obtain ⟨l⟩ := PairGrid.build j.ground.regular.finite x x uv
  have each (n : ℕ) (bound : n ≤ l.n) :
      read (j.h x (l.date n)) = read (j.h x u) := by
    induction n with
    | zero => rw [l.first]
    | succ n ih =>
      have prev := Nat.le_of_succ_le bound
      refine Eq.trans ?_ (ih prev)
      by_cases same : j.h x (l.date (n+1)) = j.h x (l.date n)
      · exact congrArg read same
      obtain ⟨w,act,eq⟩ := PairGrid.active (A:=j.A) l run bound same
      have held : j.h x w = j.h x (l.date n) := eq
      have left := (l.point prev).1
      have right := (l.point prev).2.1
      have date : l.date n ∈ Set.Ico e.u s.summit :=
        ⟨first.date.1.trans left, right.trans_lt last.date.2⟩
      have hot : d ≤ heightAt j e.x i (l.date n) :=
        first.age.ge.trans (c.mono first.date (early.trans_eq first.age.symm) left date.2.le)
      have cool : heightAt j e.x i (l.date n) < f := by
        by_contra! late
        have le := last.before c (early.trans order) date late
        exact (l.strict n (n+1) (by omega) bound).not_ge
          ((l.point bound).2.1.trans le)
      have site := c.position date
      have live : (j.cell (j.h x (l.date n))).2.kind = .member :=
        run.live _ ⟨left,right⟩
      have kept : (j.cell (j.h x (l.date (n+1)))).2.kind = .member :=
        run.live _ ⟨(l.point bound).1,(l.point bound).2.1⟩
      have off : (A.frame.cell j.n (j.h x w)).2.core.val.age.val ≠ j.s.U-1 := by
        rw [held]
        have := (stages j.s).2
        change heightAt j e.x i (l.date n) ≠ j.s.U-1
        omega
      obtain ⟨aux,adv,⟨head,old⟩,bits⟩ := Caller.Field.fullStep (n:=j.n) A act.called
        (show (j.cell (j.h x (l.date (n+1)))).2.kind.live by rw [kept];decide) off
      let z := Caller.Field.sampleAt A j e.x i w
      have face : z.center.head = Live.face (j.cell (j.h x (l.date n))).2
          (Caller.bank A.frame j.n (j.h x (l.date n))).fresh := by
        rw [← held];exact head
      have sameMem : z.center.old = Caller.bank A.frame j.n (j.h x (l.date n)) := by
        rw [← held];exact old
      have now : z.center.head.age = heightAt j e.x i (l.date n) := by rw [face];rfl
      have pos : z.center.head.addr = i := by rw [face];exact site
      have bound : j.s.compute ≤ z.center.head.age :=
        (Nat.le_add_right _ _).trans (early.trans (hot.trans_eq now.symm))
      have reply := Legal.assigned (k:=idx) (s:=j.s) z adv aux
        (by rw [face];exact decide_eq_true live) bound (by rw [now];omega)
        (Or.inl low) (cmd:=.keep) (by
          rw [now,pos]
          exact ops _ hot cool)
      rw [sameMem] at reply
      exact (bits idx small).trans reply
  have good := each _ le_rfl
  rw [l.last] at good
  exact good


end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

