module

public import Gacs.Paper.Frontier.WorkBandStateAt

/-! §19.5. At the end of each Legalize pass, the actual narrow orders select the majority on both rails of just one source. All other ordinary and check rails keep their old bits. -/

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
    (b : Stretch j o lo hi pivot)

namespace Legal
variable {d : ℕ} {c : ℕ → ℕ → Time} {h : Fin 6} {u' : Fin 3}

open Pulse Pulse.BusRun

def choice (lane : Bool) := Act.vote (none,Slot.box (Slot.check 0) lane)
  (none,Slot.box (Slot.check 1) lane) (none,Slot.box (Slot.check 2) lane)

theorem tallyVote (h : Fin 6) (lane : Bool) :
    sets (tally (bank h) (Slot.check 0)) (Slot.box (bank h) lane) (choice lane) := by
  refine ⟨rfl,?_⟩
  intro o clear
  have share : sharedSlot (Slot.box (bank h) lane) = true := by
    fin_cases h <;> cases lane <;> rfl
  have mirrorVote : (Live.mirror (o.majority (bank h) 19 20 21)).action (Slot.box (bank h) lane) =
      choice lane := by
    simp only [Live.mirror,share,ite_true]
    cases lane <;> simp [choice,Orders.majority,Orders.act,Slot.box,Slot.check]
  change (Live.merge (Live.mirror (o.majority (bank h) 19 20 21)) {}).put = none ∧
    (Live.merge (Live.mirror (o.majority (bank h) 19 20 21)) {}).move (Slot.box (bank h) lane) = none ∧
    (Live.merge (Live.mirror (o.majority (bank h) 19 20 21)) {}).action (Slot.box (bank h) lane) = _
  refine ⟨rfl,?_,mirrorVote⟩
  change (if sharedSlot (Slot.box (bank h) lane) then o.move (Slot.box (bank h) lane) else none) = none
  rw [clear.2.1,ite_self]

theorem tallySpare {l w : ℕ} (diff : l ≠ w) (lane : Bool) :
    sets (tally w (Slot.check 0)) (Slot.box l lane) .keep := by
  refine ⟨rfl,?_⟩
  intro o cl
  have sep : ∀ r, Slot.box l lane ≠ Slot.box w r := by
    intro r;cases lane <;> cases r <;> simp [Slot.box] <;> omega
  have low : clearAt (o.majority w 19 20 21) (Slot.box l lane) := by
    refine ⟨cl.1,cl.2.1,?_⟩
    simp only [Orders.majority,Orders.act,ite_eq_right (sep _),cl.2.2]
  obtain ⟨e,m,a⟩ := low.mirror.row (w:={}) rfl
  exact ⟨e,m,a⟩

end Legal
end Cycle

end
end Gacs.Paper.Frontier.WorkBand
