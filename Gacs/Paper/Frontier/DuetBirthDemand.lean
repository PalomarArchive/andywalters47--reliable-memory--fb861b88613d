module

public import Gacs.Paper.Frontier.DuetVacancy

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
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

/-- With no earlier accepted commitment, use the vacancy at the
previous integer. For a late birth the anchor is one upper period
before the later of that integer and the start of the task. -/
theorem birthDemand : BirthDemand := by
  intro g j e wet init s strike missing
  have lag := Duet.lag e init (backArc g e wet init s strike)
  have pos : 0 < e.u := zero_le.trans_lt lag
  obtain ⟨n,grid,none,empty⟩ := previousEmpty missing pos
  have nu : (n:Time) < e.u := (lt_add_one _).trans_eq grid
  obtain ⟨t,y,hit,after,stop⟩ := earlyHit s strike
  have au : e.a < e.u := by
    have first := e.event.1
    split at first
    · exact False.elim (pos.ne' first)
    exact first.1
  have hand : protectedReads j.r j.h := fun _ _ =>
    Nineteen.transparent j.r j.h j.gridline j.ground.regular
      (j.guarded_handover (Assembly.receiver.room g) init)
  have std := ((Assembly.receiver.design g).wire j.n).standard
  rcases le_or_gt e.u j.s.next.high with early|late
  · have cover (p : Time) (l : p ≤ e.u) : Twenty.guarded j.r j.h e.x p true := by
      apply atAnchor wet hit
      refine ⟨(l.trans_lt after).trans_le le_self_add,stop.trans ?_⟩
      have base : 0 ≤ p := zero_le
      rify at au early base ⊢;linarith only [base,au,early]
    have born : Ten.birth j.U.L (decoded j.r j.h) e.x e.u :=
      ⟨e.event.2.1,_,⟨n,nu,fun v l hi => empty v ⟨l.le,hi⟩⟩,none⟩
    have initAt := Stage.earlyFound j.r j.h j.gridline hand std (cover 0 zero_le) early born
    exact Or.inl ⟨early,fun p l _ => cover p l,initAt⟩
  let b := max (n:Time) e.a
  have nb := le_max_left (n:Time) e.a
  have ab := le_max_right (n:Time) e.a
  have bu : b < e.u := max_lt nu au
  have T : j.s.next.high ≤ b := by
    apply le_trans _ nb
    rw [←grid,←Nat.cast_succ] at late
    unfold Level.high at late ⊢
    exact Nat.cast_le.mpr (Nat.le_of_lt_succ (Nat.cast_lt.mp late))
  have one : 1 ≤ j.s.next.high := by
    unfold Level.high
    exact_mod_cast (show 1 ≤ Eleven.upper j.s.next.plan.R j.s.next.n from
      (scales_pos j.s.next.plan.large j.s.next.n).2.2)
  let a := b-j.s.next.high
  have eq : a+j.s.next.high = b := tsub_add_cancel_of_le T
  have wide : Twenty.guarded j.r j.h e.x a true := by
    apply atAnchor wet hit
    refine ⟨lt_of_le_of_lt (le_self_add.trans eq.le) ((bu.trans after).trans_le le_self_add),
      stop.trans ?_⟩
    rw [show a+3*j.s.next.high = a+j.s.next.high+2*j.s.next.high by ring,eq]
    exact add_le_add_left ab _
  have guard : Twenty.guarded j.r j.h e.x a false := by
    rintro v time ⟨z,side,bad⟩
    apply wide v time
    refine ⟨z,?_,bad⟩
    rw [Ten.in_I] at side ⊢
    simp only [Bool.false_eq_true,ite_false,ite_true] at side ⊢
    omega
  have birth : newborn j.r j.h e.x a e.u := by
    have first : Seven.nextSwitch (decoded j.r j.h) e.x e.a e.u := by
      have step := e.event.1
      split at step
      · exact False.elim (pos.ne' step)
      exact step
    change ¬ j.U.L.present (decoded j.r j.h e.x (a+j.s.next.high)) ∧
      Seven.nextSwitch (decoded j.r j.h) e.x (a+j.s.next.high) e.u ∧ e.u ≤ a+2*j.s.next.high
    rw [show a+2*j.s.next.high = a+j.s.next.high+j.s.next.high by ring,eq]
    erw [empty b ⟨nb,bu⟩]
    exact ⟨none,⟨bu,first.2.1,fun v l h => first.2.2 v (ab.trans_lt l) h⟩,
      grid.ge.trans (add_le_add nb one)⟩
  exact Or.inr ⟨a,guard,birth,Twenty.locate j.r j.h j.gridline hand std guard birth⟩

#print axioms birthDemand

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

