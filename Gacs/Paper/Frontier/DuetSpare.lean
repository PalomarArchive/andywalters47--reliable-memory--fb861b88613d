module

public import Gacs.Paper.Frontier.DuetHeld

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

theorem Column.spare {l : ℕ} (c : Column e s i) (h : Fin 6) (lane : Bool)
    (x : Beat e s i d u) (y : Beat e s i f v) (df : d ≤ f)
    (low : cycleAt j.s h ≤ d) (high : f ≤ leave j.s h)
    (fit : l < 30) (ordinary : l ≠ Slot.decoded)
    (source : l = bank h → f ≤ Legal.ballot j.s h)
    (checks : ∀ v : Fin 3, l = Slot.check v.val → Legal.stored j.s h v ≤ d) :
    Serving.plane j e.x v i (Slot.box l lane) =
    Serving.plane j e.x u i (Slot.box l lane) := by
  have room : 400000000 ≤ j.s.plan.R :=
    (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
  have stop := (endBounds j.s h room).2.2
  refine c.keep x y ((Nat.le_add_right _ _).trans low) df (high.trans_lt stop) (railLow fit lane) ?_
  intro n past before
  by_cases done : Legal.ballot j.s h ≤ n
  · rw [votes i room done (before.trans_le high)]
    exact tallySpare (fun eq => before.not_ge ((source eq).trans done)) lane
  rcases checkCall i room (low.trans past) (not_le.mp done) with
    rest | ⟨t,decode⟩ | ⟨v,encode⟩
  · rw [rest]; exact setsOfSilent noJob
  · rw [decode];exact decodeSpare (Ribbon.receiver305 g) j h c.on fit ordinary lane
  rw [encode]
  apply encodeSpare (Ribbon.receiver305 g) j v c.on fit lane
  by_cases diff : l = Slot.check v.val
  · have charge := checks v diff
    unfold Legal.stored pulseStart Pulse.endAge at charge
    right
    change 2*j.s.Q + 3*(Legal.shape j.s v).duration ≤ n - writeAge j.s h v
    omega
  exact Or.inl diff


theorem Column.store {h : Fin 6} {k : Fin 3} (c : Column e s i) (lane : Bool)
    (x : Beat e s i (Legal.stored j.s h k) u) (y : Beat e s i (leave j.s h) v) :
    Serving.plane j e.x v i (Slot.box (Slot.check k.val) lane) =
    Serving.plane j e.x u i (Slot.box (Slot.check k.val) lane) := by
  have room : 400000000 ≤ j.s.plan.R :=
    (show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g)
  have small : bank h ≤ 3 := (Systematic.source_limits _).2
  have start : cycleAt j.s h ≤ Legal.stored j.s h k := by
    rw [Legal.stored,pulseStart,Pulse.endAge,Legal.adjacent]
    simp only [startRead];omega
  have order := (storedBy (Ribbon.receiver305 g) j h k).2.trans
    (endBounds j.s h room).2.1.le
  refine c.spare h lane x y order start le_rfl
    (by unfold Slot.check;omega) (by unfold Slot.check Slot.decoded;omega)
    (by intro e;unfold Slot.check at e;omega) ?_
  intro w eq
  have both : k = w := Fin.ext (by unfold Slot.check at eq;omega)
  rw [both]


end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

