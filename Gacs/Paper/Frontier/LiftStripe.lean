module

public import Gacs.Paper.Frontier.LiftRelay
public import Gacs.Paper.Frontier.GlassPlate
public import Gacs.Paper.Uniform.LiveParityFunded

/-! §19.13. The relay puts the addressed latent digits on the
actual encoder input. A run of the existing physical scalar gate
sequence therefore produces the full stripe, including parity.
The sequence fits the current color slot. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Start.LiftSlot
open Twelve Thirteen Gacs.Paper.Uniform Live Live.Parity
open Strong (Word)
open scoped Classical
noncomputable section
variable {s : Level} {t i n r : ℕ} {b : Bool}
open Ribbon Height
set_option maxRecDepth 3200
set_option maxHeartbeats 900000
open RS
variable (ok : Scale s.plan r) (lane : Lane s b) (x : Parity.Trace)

abbrev shape (s : Level) := Header.atLevel s Slot.util

theorem budget (ok : Scale s.plan r) :
    2*s.Q + 3*(shape s).duration ≤ Visit.code ⟨s,0,305⟩ :=
  (Parity.Pulse.header ok (show Slot.util < 30 by decide)).price

def EndsAt (lane : Lane s b) (x : Parity.Trace) :=
    ∀ i < s.Q, lane.seen i (2*s.Q) (x 0 i)

include ok
theorem warmWord (trace : EndsAt lane x) :
    laidOut s (asleep s b) x 0 := by
  intro i h
  have fit := (Header.payable s ok (show Slot.util < 40 by decide)).fit
  have here : i < s.Q := h.trans_le <|
    (Nat.mul_le_mul_right (54*s.P) (show checks s ≤ checks s + 8 by omega)).trans fit
  rw [below]
  exact (lane.stable i here (by omega) le_rfl (trace i here)).2

theorem generated (trace : EndsAt lane x)
    (run : (shape s).Phase (Live.low Slot.util) x 0) :
    wordAt (checks s) (degree s r) Slot.util (x (shape s).duration) =
      Ribbon.canonical ok (asleep s b) := by
  have h := writeBack ok (asleep s b) x (show Slot.util < 40 by decide) (warmWord ok lane x trace) run
  rw [zero_add] at h
  exact h

theorem encoded (trace : EndsAt lane x)
    (run : (shape s).Phase (Live.low Slot.util) x 0) :
    Header.read (checks s) (degree s r) (54*s.P) (Live.low Slot.util) (Live.high Slot.util)
      (shape s).duration (fun _ : Fin 1 => x) =
      Stripes.encode (degree s r) (Header.identity (checks s) 1) (header_room s ok)
        (scalarInput s r (asleep s b)) := by
  have out := Header.encoded (X:=fun _ : Fin 1 => x) (t:=0)
    (Header.payable s ok (show Slot.util < 40 by decide)) (fun _ => run)
  rw [packedInfo ok _ x (warmWord ok lane x trace),zero_add] at out
  exact out

end
end Gacs.Paper.Frontier.Start.LiftSlot
