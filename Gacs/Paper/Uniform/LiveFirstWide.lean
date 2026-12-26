module

public import Gacs.Paper.Uniform.LiveLoaded
public import Gacs.Paper.Uniform.LiveRibbonQuiet
public import Gacs.Paper.Uniform.LiveLocalPayload

/-! §§19.3,19.11. The literal, funded program on a tiled upper
row. At the first Unload each colony sees its actual old
payload packet zero. All the packet images are from the same
physical line that drives the two scalar reads. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Template Access Seventeen Desk Desk.Wave Frontier Twenty
open Desk.Wave.LocalCopy
open scoped Classical Template.Eval
noncomputable section
variable {s : Level} {p : Plan} {m : ℕ} (v : Literal p m)
    (u : UpperRow s) (paint : Bool) (coins : ℕ → ℤ → Bool) (spare : Extra s)
    {x : ℤ}

def firstPiece (s : Level) : Piece s.next := ⟨0, many s.next⟩

theorem firstField (root : Turn.seat s.next x = 0) :
    initialPacket v (seed u paint coins (loaded u spare)) x = fieldAt u x (firstPiece s) :=
  everyPacket v u paint coins spare (firstPiece s) root

theorem firstWide (codec : p.codec = wires) (mode : p.mode = .guarded)
    (fund : ∀ y : Wave.Triple s, Funded v (task y))
    (ok : honest u paint) (room : Slot.boxes ≤ mailCount s) (root : Turn.seat s.next x = 0) :
    let y := triple u x
    let b := updateMode y
    spreadWord v (seed u paint coins (loaded u spare)) x (beginAt y+60*s.next.Q)
      (firstTarget b) (firstSlot s.next b) room (firstFits s.next b).upper =
      fieldAt u x (firstPiece s) := by
  have g := allRead v u paint coins (loaded u spare) codec mode fund ok
  have h : Colonies v (seed u paint coins (loaded u spare)) := fun k e => ⟨triple u k,g k e⟩
  have dry := noExtra codec
  exact (firstPayload h (g x root) mode dry room).trans (firstField v u paint coins spare root)

end
end Gacs.Paper.Uniform.Live.Systematic
