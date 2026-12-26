module

public import Gacs.Paper.Frontier.DuetGermShield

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

variable {τ : ℕ → Time}

namespace Sprout
open Time19.Chase
variable {n : ℕ}

/-- There is room for all 43 backward steps in the actual
§19.13 lift interval, even at its endpoint. -/
theorem slack {s : Level} {r : ℕ} (ok : Scale s.plan r)
    (funds : 400000000 ≤ s.plan.R) (y : Visit) (same : y.s = s) (setup : y.setup = 305) :
    s.process + Start.LiftSlot.elapsed y + 440 ≤ Rain.base s + 8000*s.Q := by
  have size := (Twelve.stages y.s).1
  subst s
  have paid : calendarFee y.setup ≤ y.s.plan.R := by
    rw [setup]
    exact le_trans (by decide : calendarFee 305 ≤ 400000000) funds
  have slot := y.inTime paid
  have l : Start.LiftSlot.cycle y ≤ y.cycle true := by
    simp only [Start.LiftSlot.cycle,Visit.cycle,Visit.runSlice,ite_true]
    omega
  have left := Nat.mul_le_mul_left y.s.next.P l
  have fee : 2*y.s.Q + 3*(Start.LiftSlot.shape y.s).duration ≤ y.code := by
    simp only [Visit.code,setup]
    exact Start.LiftSlot.budget ok
  unfold Start.LiftSlot.elapsed Rain.base Level.U Level.stop
  unfold Visit.total Visit.refreshCost Visit.passCost at slot
  have enough : y.code = 347*y.s.Q := by rw [Visit.code,setup]
  omega

theorem germFree : GermFree := by
  intro g j o i a w t patch poll left right row v date
  dsimp only
  intro kind low high
  have room : 400000000 ≤ j.s.plan.R :=
    (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
  have highBound := slack (s:=j.s) (Ribbon.receiver305 g).scale room
    ⟨j.s,(j.data (pitch j o i) v).core.val.addr.val,305⟩ rfl rfl
  have size := (Twelve.stages j.s).1
  have floor : 400000000*j.s.Q ≤ j.s.compute := by
    have k : 0 < j.s.plan.K := j.s.plan.positive
    have p : 0 < j.s.next.P := (Eleven.lengths j.s.plan (j.s.n+1)).2.2.1
    unfold Level.compute
    exact Nat.mul_le_mul_right _ (room.trans ((Nat.le_mul_of_pos_left _ k).trans
      (Nat.le_mul_of_pos_right _ p)))
  exact shield patch poll left right row date ⟨kind,(by unfold Level.process at low;omega),
    (by omega)⟩

end Sprout

end Ridge

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

