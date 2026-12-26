module

public import Gacs.Paper.Frontier.WorkBandLegalMap

/-! §19.5. A source stays fixed up to its ballot and both rails of every check stay fixed all the way from the final encoding pulse to the end of the pass. These are actual field statements on the observed strip. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}


namespace Cycle
open Stage.Pending Loading


open Live.Parity.Height Live.Recover
open scoped Control
variable {installed : Literal (Receiver.plan 305) 128} {g : Goal} {K : ℕ}
    (a : Assembly.Sized g K installed) {δ : ℝ} (j : Stage a.design δ)
    (b : Serving.Deck j o lo hi pivot (Legal.enter j.s))

namespace Legal
variable {d : ℕ} {c : ℕ → ℕ → Time} {h : Fin 6} {u' : Fin 3}

variable {l first last : ℕ}

include b

theorem fixedRails (h : Fin 6) (lane : Bool) (site : i < j.s.Q)
    (low : cycleAt j.s h ≤ first) (high : last ≤ leave j.s h)
    (fit : l < 30) (ordinary : l ≠ Slot.decoded)
    (source : l = bank h → last ≤ ballot j.s h)
    (checks : ∀ v : Fin 3, l = Slot.check v.val → stored j.s h v ≤ first) :
    Serving.fixed j o lo hi i first last (Serving.pin j (Slot.box l lane)) := by
  have bounds := dates j.s h b.room
  have stop : leave j.s h < j.s.process := bounds.2.1.trans_lt
    (bounds.2.2.1.trans_le ((Nat.le_add_right _ _).trans bounds.2.2.2.le))
  refine heldAt a j b site (Or.inl (railLow fit lane))
    (bounds.1.trans low) (high.trans_lt stop) ?_
  intro e past before
  by_cases done : ballot j.s h ≤ e
  · rw [votes i b.room done (before.trans_le high)]
    exact tallySpare (fun eq => before.not_ge ((source eq).trans done)) lane
  rcases checkCall i b.room (low.trans past) (not_le.mp done) with
    rest | ⟨t,decode⟩ | ⟨v,encode⟩
  · rw [rest]; exact setsOfSilent noJob
  · rw [decode];exact decodeSpare a j h site fit ordinary lane
  rw [encode]
  apply encodeSpare a j v site fit lane
  by_cases diff : l = Slot.check v.val
  · have charge := checks v diff
    unfold stored pulseStart Pulse.endAge at charge
    exact Or.inr (by omega)
  exact Or.inl diff

theorem sourceFixed (h : Fin 6) (lane : Bool) (site : i < j.s.Q)
    (fit : 1 ≤ l) (small : l ≤ 3)
    (due : l = bank h → last ≤ ballot j.s h) (endAt : last ≤ leave j.s h) :
    Serving.fixed j o lo hi i (cycleAt j.s h) last (Serving.pin j (Slot.box l lane)) := by
  exact fixedRails a j b h lane site le_rfl endAt (by omega)
    (by unfold Slot.decoded;omega) due (by intro v bad;unfold Slot.check at bad;omega)

theorem checkFixed (h : Fin 6) (v : Fin 3) (lane : Bool) (site : i < j.s.Q) :
    Serving.fixed j o lo hi i (stored j.s h v) (leave j.s h)
      (Serving.pin j (Slot.box (Slot.check v.val) lane)) := by
  have small : bank h ≤ 3 := (Systematic.source_limits _).2
  have start : cycleAt j.s h ≤ stored j.s h v := by
    rw [stored,pulseStart,Pulse.endAge,adjacent]
    simp only [startRead];omega
  refine fixedRails a j b h lane site start le_rfl
    (by unfold Slot.check;omega) (by unfold Slot.check Slot.decoded;omega)
    (by intro e;unfold Slot.check at e;omega) ?_
  intro w eq
  have both : v = w := Fin.ext (by unfold Slot.check at eq;omega)
  rw [both]

end Legal
end Cycle

end
end Gacs.Paper.Frontier.WorkBand

