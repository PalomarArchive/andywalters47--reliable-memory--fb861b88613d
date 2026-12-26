module

public import Gacs.Paper.Uniform.LiveCallerPending

/-! §19.1. The actual pending scalar rows are a local loading interval, then the distributed parity schedule with one live instruction every three ages. The pulse calendar fits inside the charged pass at every pitch. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Caller
open Twelve Thirteen Seventeen Template Systematic
open scoped Classical Template.Eval Control
noncomputable section
variable {s : Level} {p : Access.Plan} {i : Ten.Input View}

namespace PulseIO
open Parity Parity.Pulse Parity.Pulse.BusRun Twenty
variable {w : Visit} {j : Fin 3} {k r t : ℕ}
open Last

def phase (s : Level) (l : Fin 3) := (Last.row s l).phase (Live.low (Slot.vote l.val))
def offset (s : Level) (l : Fin 3) := endAge s (opening s l)
def moment (s : Level) (l : Fin 3) (z : ℕ) := offset s l + 3*z
def gate (s : Level) (l : Fin 3) (z : ℕ) := moment s l z + 1
def load (s : Level) (i : ℕ) : Act := if i ≤ Desk.stem Access.fixed s then
  .copy (none,Live.low resultSlot) else .fill false

theorem packed (s : Level) (l : Fin 3) (i t : ℕ) :
    ops s l i t =
      Syntax.execute (Last.row s l) (Live.low (Slot.vote l.val)) (t-opening s l) i
        (write Header.prepared (load s i)) := by
  rw [ops,Last.decode]
  simp only [Last.request,Syntax.prepareNarrow,Syntax.preparedBit,Syntax.stop,Scope.number,
    whole,Track.slot,Int.toNat_natCast,ite_true,show ¬(0:ℕ)=6 by decide,ite_false,load]
  rfl

theorem warm (l : Fin 3) (i : ℕ) (h : t < offset s l) :
    ops s l i t = write Header.prepared (load s i) := by
  have q := (stages s).1
  unfold offset endAge at h
  rw [packed,Syntax.execute,ite_eq_left (by change t-opening s l < 2*s.Q;omega)]

theorem schedule (ok : Height.Scale s.plan r) (l : Fin 3) (z : ℕ)
    (h : z ≤ (Last.row s l).duration) :
    opening s l ≤ moment s l z ∧ moment s l z ≤ opening s l + fee s := by
  have p := (Pulse.header ok (hasSlot l)).price
  change 2*s.Q+3*(Last.row s l).duration ≤ fee s at p
  unfold moment offset endAge;omega

theorem narrow (l : Fin 3) (z i : ℕ) (h : z < (Last.row s l).duration)
    (lo : moment s l z ≤ t) (hi : t < moment s l (z+1)) :
    ops s l i t = if t = gate s l z then phase s l z i else {} := by
  rw [packed]
  exact Pulse.gate (a:=Last.row s l) rfl z h lo
    (by unfold moment offset at hi;omega) _

end PulseIO

end
end Gacs.Paper.Uniform.Live.Caller

