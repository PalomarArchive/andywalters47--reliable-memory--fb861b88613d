module

public import Vote.Copy
public import Vote.Tapes
public import Gacs.Paper.Frontier.ChargePrinted

/-! CLAUDE_1, 22 December 2026. The lab's ChargeRetain for a general recovery window. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Charge.Any
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Stage Stage.Ballot Stage.Pending Shelter
open Live Live.Access Live.Parity Live.Parity.Height
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 4300
set_option maxHeartbeats 1800000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val}
  {e : j.RecoveryWindow} {s : Level} {k r : Fin 3}


open Banks.Patch
variable {h : Plan e} {i : ℕ} {u t v : Time} {bit value : Bool} {m : Fin 3}

open Live.Desk
variable {z₀ : Ten.Input j.U.S} {p : Banks.Place j.s} {d : Banks.Digit j.s (picked g).degree}

variable {scar : Fin 2 → ℕ}

/-- Expose the same trajectory and geometry hypothesis used by
Curtain.run. The eventual carrier can retain these witnesses. -/
def Covered (h : Plan e) (scar : Fin 2 → ℕ) :=
  ∀ (p : Banks.Place j.s), Twenty.outside scar p.val →
    ∀ d : Banks.Digit j.s (picked g).degree, Holds h (Banks.column p d)

def Receipts (h : Plan e) (z₀ : Ten.Input j.U.S) (m : Fin 3) (scar : Fin 2 → ℕ) :=
  ∀ (p : Banks.Place j.s), Twenty.outside scar p.val →
    ∀ d : Banks.Digit j.s (picked g).degree,
    ∃ u, Joined h (Banks.column p d) (Banks.upper p) (payload z₀ p d) m u

theorem receipts (both : Twin h z₀ m) (positions : Covered h scar) : Receipts h z₀ m scar :=
  fun p away d => registers both (positions p away d)

/-- A paid vote slot survives all subsequent passes, including
switches at the same age as the end of its own pass. -/
theorem Path.keepPulse (start : Path h i u) (seen : Reading h t)
    (le : u ≤ t) (written : age e i u = Banks.leave j.s k) (bit : Bool) :
    (mem e i t).narrow (Slot.box (Slot.vote k.val) bit) =
      (mem e i u).narrow (Slot.box (Slot.vote k.val) bit) := by
  let key := Slot.box (Slot.vote k.val) bit
  refine start.advance le seen.until (fun _ x => x.narrow key = (mem e i u).narrow key) rfl ?_
  intro v dv d y _ _ move prior
  have a := written.symm.le.trans (start.mono _ _ le_rfl dv.1 (dv.2.trans seen.until).le)
  have b := (start.mono _ _ dv.1 dv.2.le seen.until.le).trans (seen.available start.on).2
  exact (move.afterPulse bit start.on (picked g).scale a b).trans prior

/-- The physical reading of each dry pass and its actual printed bit.
Agreement is only needed in the separate case with a struck Process. -/
theorem accepted (h : Plan e) (dry : liveBank h k) : Six.readJob j.s (trace h k) :=
  readAtPass (picked g) j (r:=k) (lateZone h dry)

theorem vote (dry : liveBank h k) (both : Joined h (Banks.column p d) (Banks.upper p) value m u)
    (seen : Reading h t) (z₀ : Ten.Input j.U.S) :
    (mem e (Banks.column p d) t).narrow (Slot.box (Slot.vote k.val) (Banks.upper p)) =
      Banks.atBit (picked g) j p d ((packet (picked g) j).code.encode
        (pulse (picked g) j (output z₀ (Six.bit j.s (trace h k))))) := by
  let i := Banks.column p d
  let l := Banks.leave j.s k
  let v := Caller.Field.moment (picked g) j e.y (h.pa k) (h.pb k) i l
  have on := both.path.on
  have z := lateZone h dry
  have due := Banks.sequence j.s k
  have first : Six.active j.s k ≤ l := due.copying.le.trans (Banks.distance j.s k).2.2
  have q := (Banks.Patch.ticks (picked g) j z).cut i on l first le_rfl
  have date : v ∈ Set.Icc (h.pa k) (h.pb k) := q.1
  have contact := (both.early k).le.trans date.1
  have vt := date.2.trans_lt (seen.done k)
  have saved := (both.path.later contact (vt.trans seen.until)).keepPulse seen vt.le
    (k:=k) q.2.1 (Banks.upper p)
  let y := Banks.row (picked g) j e.y (h.pa k) (h.pb k) l
  have word := pulseWritten (picked g) j (r:=k) z
  have out := Banks.test (picked g) j y (Slot.vote k.val) p d
  have physical := Banks.rowOn (picked g) j (o:=e.y) (lo:=h.pa k) (hi:=h.pb k) (i:=i)
    (d:=l) (Banks.store (Slot.vote k.val) (Banks.slotBound (some k)) (Banks.upper p))
  exact saved.trans ((out.trans physical).symm.trans (congrArg (Banks.atBit (picked g) j p d) word))


end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Charge.Any
