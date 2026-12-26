module

public import Gacs.Paper.Frontier.DuetRidgeNarrowGoal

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
open Fifteen Seventeen
namespace Ridge
variable {x X O Y : ℤ} {D : Bool} {p q : Time}

/-- A call straddling the poll reads an old nonmember past Lift.
Every later member has the actual poll origin by the collar proof. -/
theorem narrow : Narrow := by
  intro g j o a w t mask d clear floor ready stop span voted quiet
  have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have early : a+j.s.high < a+2*j.s.high := by
    rw [two_mul,←add_assoc]
    exact lt_add_of_pos_right _ pos
  have start : a+2*j.s.high+j.s.high < w := by
    rw [add_assoc,←add_one_mul,show (2:Time)+1=3 by norm_num]
    exact ready
  have mark (q : Time) (range : q ∈ Set.Icc (a+2*j.s.high) w) :
      Cradle.Splice.Mark j o q d (lossJ j.s) := by
    intro k site
    have high := (voted k site).1
    have old := high.1 q (early.trans_le range.1) range.2
    exact ⟨old.1,old.2.1,high.2 q (early.trans_le range.1) range.2⟩
  have use := covered clear (floor.trans le_self_add) start stop
    (span.trans (add_le_add_left le_self_add _)) mark
  intro f away k τ window fired q read lag fail
  let i := Caller.offset j.s f k
  let x := pitch j o i
  rcases le_total q w with le|le
  · have eq : j.data x w = j.data x q :=
      congrArg (fun c => (j.cell c).2) (read.held w le window.1)
    have site := (clear.2 f away k).1.2
    have live := voted i (by unfold i;omega)
    have cell := (live.1.1 w (early.trans (le_self_add.trans_lt start)) le_rfl).1
    have low : (j.data x q).kind.live ∧ (j.data x q).kind ≠ .member := by
      rw [←eq]
      exact ⟨cell.live,cell.former⟩
    rcases fail with a|b|c
    · exact low.1.2 a.1
    · exact low.2 b.1
    have age : posAge j x w = posAge j x q :=
      congrArg (fun m => m.core.val.age.val) eq
    have funds : 400000000 ≤ j.s.plan.R := room_of_width j.s (Assembly.receiver.room g)
    exact c.2.2.2.1.not_ge ((Cradle.Glass.after (Ribbon.receiver305 g).scale funds
      ⟨j.s,(j.data x q).core.val.addr.val,305⟩ rfl rfl).trans (live.2.trans_eq age))
  have safe := quiet f away k τ window fired q read lag le
  rcases fail with a|b|c
  · exact safe (.inl a)
  · exact b.2.1 (noForeign (use f away k) q ⟨le,read.before.le.trans window.2⟩ b.1).1
  exact safe (.inr c)

end Ridge

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

