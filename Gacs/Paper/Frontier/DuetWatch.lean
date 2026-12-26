module

public import Gacs.Paper.Frontier.DuetOpenPitch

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

/-- Reuse the existing physical sweep at the same origin. The watch
is the occupied date three dwells after capture, not a premise about
the preceding period. -/
theorem watchNow (wet : e.Struck) (s : Six.Schedule (completed e).window) :
    ∃ p : j.Pending, p.y = e.x := by
  have a := s.process 0
  have enough : Six.start j.s 0 + 124000002 < Six.stop j.s 0 := by
    have size := s.above.core.size
    have fee : 120*j.s.Q + 81*j.s.Q ≤ (localVisit j.s 0).passCost := by
      unfold Visit.passCost Visit.gap localVisit
      dsimp only
      omega
    unfold Six.start Six.active Six.stop Six.untilEnd Six.first
    rw [show (localVisit j.s 0).gap = 120*j.s.Q from rfl]
    omega
  have span := Gate.distant s.above a.enter a.exit enough
  have date : e.u+3*j.s.high < e.v :=
    (add_le_add a.enter.lo.le (mul_le_mul_of_nonneg_right (by norm_num) zero_le)).trans_lt
      (span.trans_le (a.exit.hi.le.trans s.above.date.2))
  have atTime := (Twenty.first j.r j.h e.event).1
  have paid : Twenty.wideWatch j.r j.h e.x e.x e.a (e.u+3*j.s.high) (e.u+3*j.s.high) := by
    refine ⟨(wide e wet).1,by simp,add_le_add_left atTime _,
      (add_le_add_left date.le _).trans (completed e).window.stop,?_⟩
    rw [beforeNext j e ⟨le_self_add,date⟩]
    exact e.event.2.1
  exact ⟨⟨e.x,e.x,e.a,_,_,paid,le_rfl,fun t l h => by rw [le_antisymm h l]⟩,rfl⟩


end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

