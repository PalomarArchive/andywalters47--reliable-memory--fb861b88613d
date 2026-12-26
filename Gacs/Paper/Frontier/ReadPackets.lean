module

public import Gacs.Paper.Frontier.PinPacket
public import Gacs.Paper.Frontier.Assembly

/-! §19.5 → L. Read the scalar stripe before testing its acceptance. The omitted banks have zero-length data, so their empty-packet readers cannot veto the scalar reading. The bottom letter and its execution remain unchanged. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open Eleven Twelve Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Parity
open Seventeen Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section
namespace Ribbon
open Parity.Height

variable {s : Level} {r : ℕ}


def utilPacket (p : Tower) (n : ℕ) (ok : Scale p.plan r) :
    Packet (p.lev n) (p.floor n).S where
  length := checks (p.lev n)
  degree := degree (p.lev n) r
  t := 4
  protects := le_rfl
  room := header_room (p.lev n) ok
  lanes := 1
  occupied := by decide
  place := Parity.Header.identity _ _
  read v := Parity.Header.read _ _ (RS.width (degree (p.lev n) r))
    (Live.low Slot.util) (Live.high Slot.util) 0 (narrowRows (sites p n v))

def payPacket (p : Tower) (n : ℕ) (ok : Scale p.plan r) (_q : Piece (p.lev n)) :
    Packet (p.lev n) (p.floor n).S where
  length := 0
  degree := degree (p.lev n) r
  t := 4
  protects := le_rfl
  room := dummyRoom (p.lev n) ok
  lanes := 1
  occupied := by decide
  place := Parity.Header.identity 0 1
  read _ := (RS.Stripes.code (degree (p.lev n) r) (Parity.Header.identity 0 1)
    (dummyRoom (p.lev n) ok)).encode (emptyPacket (p.lev n) r)

variable {p : Tower} {n : ℕ}
def wires (p : Tower) (n : ℕ) (ok : Scale p.plan r) (room : Room (p.lev n) r) :
    Wires p n where
  header := utilPacket p n ok
  payload := payPacket p n ok
  combine t _ := LetterRead.combine (p.lev n) (p.slots n) (front room t) (WidthZero.empty _)
  hue t := LetterRead.color (p.lev n) (p.slots n) (front room t)
  random t := LetterRead.draw (p.lev n) (p.slots n) (front room t)
  store := putRand room

end Ribbon
end
end Gacs.Paper.Frontier
