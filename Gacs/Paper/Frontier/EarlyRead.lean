module

public import Gacs.Paper.Frontier.EarlyArmed
public import Gacs.Paper.Frontier.EarlyRise
public import Gacs.Paper.Frontier.Receiver

/-! §§19.5, 20.3, 21.3. Eight digits of the received scalar suffice for
activation on the installed reader. The full payload is irrelevant.
If the control word is malformed the actual reader uses an idle cell. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Start
open Eleven Twelve Thirteen Fourteen Nineteen Twenty Gacs.Paper.Uniform
open Strong (Word)
open Binary (bit depth timer both kind watch localData)
open Template.Eval (bears)
open scoped Classical
noncomputable section

variable {s : Level}

open Live Live.Parity Twenty
open Parity.Height

set_option maxRecDepth 3400 in
theorem rawRead {a : Upper.Sizes} (t : LetterRead.HeadWord s a)
    (x : Packets s a.packet) (ok : armed s.next (LetterRead.ctl s a t)) :
    Control.firstRead (LetterRead.raw s a t x).2.1 := by
  have fresh := decodedFirst t ok
  have live : (LetterRead.fetch s a t).kind ≠ .vac :=
    fun k => Kind.noConfusion (fresh.1.symm.trans k)
  rw [LetterRead.raw,LetterRead.combine,LetterRead.base,LetterRead.read,dite_eq_right live]
  simp only [LetterRead.write,Option.map_some,LetterRead.unpacked]
  exact fresh

open Ribbon
variable {r : ℕ} {p : Tower} {n : ℕ}
    (ok : Scale p.plan r) (room : Room (p.lev n) r)
set_option maxRecDepth 3400
set_option maxHeartbeats 1200000

theorem stained (c : Bool) (y : Upper.Raw (p.lev n) (p.slots n)) (h : Control.firstRead (p.cell (n+1) y).2) :
    Control.firstRead (p.cell (n+1) (Upper.stain c y)).2 := by
  have same : ∀ y : Upper.Raw (p.lev n) (p.slots n), (p.cell (n+1) y).2 = y.2.1 := fun _ => rfl
  have start : Control.firstRead y.2.1 := h
  refine (congrArg Control.firstRead (same _)).mpr ?_
  unfold Upper.stain
  split <;> exact start

def header (a : ScalarData s r) (fit : Room s r) :=
  LetterRead.ctl s (Solo s) (front fit a)

def digits (w : Block (p.floor n).S (p.lev n).Q) :=
  armed (p.lev n).next (header (Nineteen.unpack (utilPacket p n ok) w) room)

theorem readAtPack (z : ScalarData (p.lev n) r) (v : Piece (p.lev n) → EmptyData (p.lev n) r)
    (h : armed (p.lev n).next (header z room)) :
    Control.firstRead (p.cell (n+1) ((wires p n ok room).reader.tracks.pack z v)).2 := by
  have eq := pack_eq ok room z v
  have out := rawRead (s:=p.lev n) (a:=p.slots n) (front room z) (WidthZero.empty _) h
  have view : ∀ y : Upper.Raw (p.lev n) (p.slots n),
      (p.cell (n+1) y).2 = y.2.1 := fun _ => rfl
  refine (congrArg (fun a => Control.firstRead (p.cell (n+1) a).2) eq).mpr ?_
  exact (congrArg (fun a => Control.firstRead a) (view _)).mpr out

theorem acceptedRead (w : Block (p.floor n).S (p.lev n).Q)
    (seen : Nineteen.accepted (wires p n ok room).reader.tracks w)
    (h : digits ok room w) :
    Control.firstRead (p.cell (n+1) (content (wires p n ok room).reader.tracks w)).2 := by
  have plain : Control.firstRead (p.cell (n+1) (letter (wires p n ok room).reader.tracks w)).2 := by
    rw [letter,ite_eq_left seen]
    exact readAtPack ok room _ _ h
  exact stained _ _ plain

/-- Two intervals of up to 21 altered pitches can be charged before
reading these digits. The untouched scalar may have arbitrary values
outside the required addresses. -/
theorem protectedDigits (w fresh : Block (p.floor n).S (p.lev n).Q)
    (z : ScalarData (p.lev n) r)
    (stored : (utilPacket p n ok).read fresh = (utilPacket p n ok).code.encode z)
    (h : armed (p.lev n).next (header z room)) (bad : burst 21 2 w fresh) :
    digits ok room w := by
  have e := damaged_header ok bad
  rw [stored] at e
  unfold digits
  rw [(unpack_close _ e).1]
  exact h

end
end Gacs.Paper.Frontier.Start
