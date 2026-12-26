module

public import Gacs.Paper.Frontier.DuetTwoGoal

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

/-- Adjacent check windows have sufficient physical distance to
prevent one removed island disrupting both. -/
theorem checkGap (s : Level) (h : Fin 6) (v w : Fin 3)
    (size : 100000000000 ≤ s.Q) (order : v < w) :
    endPad s h v + 124000002 < startRead s h w := by
  have span := Nat.mul_le_mul_right (Systematic.span (localVisit s 0))
    (show v.val+1 ≤ w.val from order)
  rw [Nat.add_mul,Nat.one_mul] at span
  rw [endPad,Legal.adjacent]
  unfold startRead
  dsimp only
  rw [show Systematic.span (localVisit s 0) =
    120*s.Q + 2*(localVisit s 0).code from rfl] at span ⊢
  omega

theorem checkDates (s : Six.Schedule (completed e).window) (h : Fin 6) (v : Fin 3) :
    ∃ a b, Gate (completed e).window s.pivot s.summit (startRead j.s h v) a ∧
      Gate (completed e).window s.pivot s.summit (endPad j.s h v) b ∧
      a + 62000000*j.s.high < b := by
  have room : 400000000 ≤ j.s.plan.R :=
    (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
  have bound : writeAge j.s h v + (localVisit j.s 0).code ≤ Warp.ready (localVisit j.s 0) := (between (Ribbon.receiver305 g) j h v).2.2.2
  have lim := Legal.dates j.s h room
  have start : j.s.compute ≤ startRead j.s h v := by
    unfold startRead
    exact (lim.1.trans le_self_add).trans le_self_add
  have size := s.above.core.size
  have spread : startRead j.s h v + 124000002 < endPad j.s h v := by
    rw [endPad,Legal.adjacent]
    omega
  have last : endPad j.s h v ≤ j.s.growing := by
    have big := (stages j.s).2
    unfold endPad
    omega
  obtain ⟨a,left⟩ := s.above.pass room start ((Nat.le_add_right _ _).trans (spread.le.trans last))
  obtain ⟨b,right⟩ := s.above.pass room (start.trans ((Nat.le_add_right _ _).trans spread.le)) last
  exact ⟨a,b,left,right,Gate.distant s.above left right spread⟩

#print axioms checkDates

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

