module

public import Gacs.Paper.Frontier.DuetPaidArcGoal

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

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

theorem withinPeriod (e : j.Task) (reach : e.u ≤ v+j.s.next.high)
    (edge : v ≤ e.u) (endAt : t ≤ v+3*j.s.high) (limit : v < t+attribSpan j.s) :
    Ten.active j.s.next.high e.a t := by
  have room : 400000000 ≤ j.s.plan.R :=
    (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
  have cost : attribSpan j.s ≤ j.s.next.high :=
    le_add_self.trans (history_paid (Gap15.affordable room))
  have early := (Twenty.first j.r j.h e.event).1
  constructor
  · have pay : attribSpan j.s + j.s.next.high ≤ 2*j.s.next.high := by
      rw [two_mul]
      exact add_le_add cost le_rfl
    refine lt_of_lt_of_le ((early.trans reach).trans_lt (add_lt_add_left limit _)) ?_
    rw [add_assoc]
    exact add_le_add_right pay _
  exact endAt.trans ((add_le_add_left (edge.trans e.event.2.2.1.1.le) _).trans
    (completed e).window.stop)


theorem fullArc : FullArcGoal := by
  intro g j e wet init s strike
  unfold NotEarly at strike
  push Not at strike
  obtain ⟨t,ht,_⟩ := strike
  obtain ⟨prior,_⟩ := past e wet init ⟨t,ht⟩
  have direct {i : ℕ} (on : i < j.s.Q) {z : ℤ}
      (h : 100*|z-Nineteen.place j.s e.x i| ≤ 9*(j.s.next.B:ℤ)) :
      z ∈ Ten.I j.s.next.B e.x false :=
    protected_pitch on (by rw [sub_self,abs_zero];exact_mod_cast (limits j.s).2.1) h
  intro v stop reach i on z near w date time bad
  have d := withinPeriod e reach (le_self_add.trans stop) date time
  exact prior w (date.trans stop) ⟨z,direct on near,d,bad⟩


#print axioms fullArc

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

