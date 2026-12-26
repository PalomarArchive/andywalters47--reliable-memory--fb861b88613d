module

public import Vote.Held

/-! CLAUDE_1, 22 December 2026. The held word in the reader's own coordinates. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Charge.Any
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Stage Stage.Ballot Stage.Pending Shelter
open Live Live.Access Live.Desk Live.Parity Live.Parity.Height
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 4300
set_option maxHeartbeats 1800000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val}
  {e : j.RecoveryWindow} {z₀ : Ten.Input j.U.S} {scar : Fin 2 → ℕ} {snap : Time} {b : Bool}

/-- The word written by the vote, one column at a time, as the next reader indexes it. -/
def RawHold (h : Plan e) (z : j.U.S) (snap : Time) (scar : Fin 2 → ℕ) : Prop :=
  ∀ f : Banks.Place j.s, Twenty.outside scar f.val →
    ∀ k : Banks.Digit j.s (picked g).degree, ∀ t, snap ≤ t → t < h.summit →
    let y := Nineteen.place j.s e.y (54*j.s.P*f.val+k.val)
    j.s.growing ≤ (j.cell (j.h y t)).2.core.val.age.val →
      (Caller.bank (picked g).frame j.n (j.h y t)).narrow (Slot.box Slot.hold (decide (¬f.val < checks j.s))) =
        Banks.atBit (picked g) j f k ((packet (picked g) j).code.encode
          (Ribbon.scalarInput j.s (picked g).degree z))

theorem inHold.raw {h : Plan e} (held : inHold h z₀ b snap scar) :
    RawHold h (output z₀ b) snap scar := by
  intro f away k t le last y late
  have fund := Crossing.funded (picked g) j
  have end' : Crossing.commitAt j.s < age e (Banks.column f k) t := by
    unfold Crossing.doneAt at fund
    exact ((Nat.le_add_right _ _).trans_lt fund).trans_le late
  have eq := held f away k t le last end'
  refine Eq.trans ?_ eq
  · have up : decide (¬f.val < checks j.s) = Banks.upper f := by
      unfold Banks.upper
      by_cases lt : f.val < checks j.s <;> simp [lt]
    rw [up]
    rfl

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Charge.Any

#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Charge.Any.inHold.raw
