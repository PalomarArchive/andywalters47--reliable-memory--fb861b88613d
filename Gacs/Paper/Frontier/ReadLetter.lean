module

public import Gacs.Paper.Frontier.ReadPackets

/-! §19.5 → L. The actual tracks object at any level recovers the entire projected upper word. The color and Rand fields agree on every input, even when a code is malformed. -/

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


set_option maxRecDepth 3200
variable {p : Tower} {n : ℕ}
variable (ok : Scale p.plan r) (room : Room (p.lev n) r)

theorem read_join (l : Wires p n) (t : l.header.Data) (v : ∀ i, (l.payload i).Data) :
    l.reader.tracks.pack t v =
      LetterRead.unpacked (l:=(p.lev n).next) (k:=Upper.aux (p.lev n) (p.slots n)) (l.combine t v) := by
  change l.join t v = _
  rw [Wires.join]
  cases l.combine t v <;> rfl

theorem pack_eq (t : ScalarData (p.lev n) r) (v : Piece (p.lev n) → EmptyData (p.lev n) r) :
    (wires p n ok room).reader.tracks.pack t v =
      LetterRead.raw (p.lev n) (p.slots n) (front room t) (WidthZero.empty _) := by
  erw [read_join (wires p n ok room) t v,LetterRead.raw]
  dsimp only [wires]

theorem roundTrip (z : (p.floor (n+1)).S)
    (h : z.2.1.kind = .vac → z = Upper.vacancy (p.lev n).next (Upper.aux (p.lev n) (p.slots n))) :
    (wires p n ok room).reader.tracks.pack
      (scalarInput (p.lev n) r z) (fun _ => emptyPacket (p.lev n) r) = z := by
  rw [pack_eq]
  erw [recover room z]
  have f := LetterRead.restored (s:=p.lev n) (a:=p.slots n) z h
  rw [WidthZero.unique (s:=p.lev n) (Upper.project (p.lev n) (p.slots n) z.2).2] at f
  exact f

theorem stores (b : Bool) (t : ScalarData (p.lev n) r) :
    (wires p n ok room).random ((wires p n ok room).store b t) = b :=
  sample room b t

theorem channel (z : Upper.Raw (p.lev n) (p.slots n)) :
    (p.floor (n+1)).L.rand z = z.1 := rfl

theorem ink (z : Upper.Raw (p.lev n) (p.slots n)) :
    ((p.floor (n+1)).display z).color 0 = z.2.1.core.val.color := rfl

theorem random (t : ScalarData (p.lev n) r)
    (v : Piece (p.lev n) → EmptyData (p.lev n) r) :
    (p.floor (n+1)).L.rand ((wires p n ok room).reader.tracks.pack t v) =
      (wires p n ok room).random t := by
  rw [pack_eq ok room t v,channel]
  rw [LetterRead.coin (p.lev n) (p.slots n) (front room t) (WidthZero.empty _)]
  dsimp only [wires]

theorem hue (t : ScalarData (p.lev n) r)
    (v : Piece (p.lev n) → EmptyData (p.lev n) r) :
    ((p.floor (n+1)).display ((wires p n ok room).reader.tracks.pack t v)).color 0 =
      (wires p n ok room).hue t := by
  rw [pack_eq ok room t v,ink]
  rw [LetterRead.hue (p.lev n) (p.slots n) (front room t) (WidthZero.empty _)]
  dsimp only [wires]

end Ribbon
end
end Gacs.Paper.Frontier
