module

public import Gacs.Paper.Uniform.LiveParityIssued

/-! §§19.1–7. A common gate equation for the two
physical buses. Narrow coding acts on one scalar bit, wide
coding on each base bit independently. Only in-range references
to old registers are accepted here. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}

open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open scoped Classical Template.Eval
namespace Pulse.BusRun
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {D : Seed s}
    {x : ℤ} {z : ℕ} {y : Wave.Triple s}

inductive Lane (s : Level)
  | narrow
  | wide (bit : Fin (Seed.width s))

def bank (v : Literal p m) (D : Seed s) (x : ℤ) : Lane s → Trace
  | .narrow => registers v D x
  | .wide bit => board v D x bit

def entry (p : Plan) (U : Need) : Lane s → Orders
  | .narrow => scalarJob U (p.codec U).narrow
  | .wide _ => (p.codec U).wide

variable {U : Need}
    (b : Funded v (task y))
    (cl : Turn.rowAt D.paint (Turn.Powered.controls (D.line v t)) t)
    (h : Issued p (D.site v x t i).blur U)

include b cl h

theorem first_pin (np : ∀ b, U.scope ≠ .payload b) (u : own k)
    (mv : (scalarJob U (p.codec U).narrow).move k = none) :
    registers v D x (t+1) i k = actBit (pin v D x t i)
      (registers v D x t i k) ((scalarJob U (p.codec U).narrow).action k) := by
  obtain ⟨o,eq,nil,act⟩ := h.rail np
  have e := act k (link _ _ u) mv
  exact (terminal b cl (bound u) o eq nil e.1).trans (congrArg (actBit _ _) e.2)

theorem single (room : Slot.boxes ≤ mailCount s) (u : own k) (j : Lane s)
    (mv : (entry p U j).move k = none) (g : inputs (legal i) ((entry p U j).action k))
    (np : j = .narrow → ∀ b, U.scope ≠ .payload b) :
    bank v D x j (t+1) i k = actBit (source (bank v D x j t) i)
      (bank v D x j t i k) ((entry p U j).action k) := by
  cases j with
  | wide bit => exact actual b cl room bit (bound u) _ (h.row u mv) g
  | narrow =>
    rw [bank,first_pin b cl h (np rfl) u mv,entry]
    by_cases e : (scalarJob U (p.codec U).narrow).action k = .keep
    · rw [e];rfl
    exact depends g e (seen_source cl) _ _


end Pulse.BusRun

end
end Gacs.Paper.Uniform.Live.Parity

