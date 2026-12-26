module

public import Gacs.Paper.Frontier.DuetPairDeliveredGoal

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

variable {y : ℤ} {l : Fin 3}

theorem shortPoll (g : Goal) (j : MachineStage g) :
    reachSpan j.s < (j.s.compute:Time)*j.s.low := by
  have size : 15000000*j.s.Q < j.s.compute := by
    have q := (stages j.s).1
    have h := WorkBand.compute j.s (room_of_width j.s (Assembly.receiver.room g))
    omega
  have a := (limits j.s).2.2.2.2
  have b : 10000000*j.s.high ≤ 15000000*j.s.low := by
    rify at a ⊢
    linarith only [a]
  unfold reachSpan
  rw [mul_comm _ (j.s.Q:Time),mul_assoc]
  apply (mul_le_mul_of_nonneg_left b zero_le).trans_lt
  rw [←mul_assoc,mul_comm (j.s.Q:Time)]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast size) (limits j.s).2.2.1

theorem paidWatch (paid : PaidRow (g:=g) j o a t) (after : a+j.s.high < w)
    (endAt : w ≤ t) (sheet : Cradle.Splice.Voted j o a w dye) :
    Polled j o w ∧ ∀ i, Watch (a:=Ribbon.receiver305 g) j o i w t := by
  have past := le_self_add.trans after.le
  have vis (k : ℕ) (site : k < j.s.Q) :=
    (paid.check k site (pitch j o k) (by simp)).2
  have cost := paid.span.trans (add_le_add_left past _)
  refine ⟨⟨fun i site => vis i site w ⟨past,endAt⟩,fun i site => (sheet i site).2⟩,?_⟩
  intro i
  refine ⟨paid.ready.trans past,cost.trans_lt (add_lt_add_right (shortPoll g j) _),
    fun k site u st lag => vis k site u ⟨past.trans st.le,lag.date⟩,?_⟩
  intro k site
  have m := ((sheet k site).1.1 w after le_rfl).1
  exact ⟨m.live,m.former⟩

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

