module

public import Gacs.Paper.Frontier.ColumnDamage

/-! §19.5 → F. The entire projected upper state survives arbitrary replacement
of two intervals of 21 lower sites, assuming the old physical block
held its code. No premise on the received packet or individual bits. -/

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

variable {v v' : Block (p.floor n).S (p.lev n).Q}

theorem dummy (w : Block (p.floor n).S (p.lev n).Q) (q : Piece (p.lev n)) :
    Nineteen.close (payPacket p n ok q) w (emptyPacket (p.lev n) r) := by
  exact ⟨fun _ => 0, fun _ diff => (diff rfl).elim⟩

theorem scalar_accepted (w : Block (p.floor n).S (p.lev n).Q) :
    Nineteen.accepted (wires p n ok room).reader.tracks w ↔ acceptable (utilPacket p n ok) w :=
  ⟨fun q => q.1, fun h => ⟨h, fun i => (unpack_close _ (dummy ok w i)).2⟩⟩

/-- A relation just on the undamaged storage. It does not presume that
the running program writes this storage, or that a decoder succeeds. -/
def encoded (w : Block (p.floor n).S (p.lev n).Q) (z : (p.floor (n+1)).S) : Prop :=
  let a := utilPacket p n ok
  a.read w = a.code.encode (scalarInput (p.lev n) r z)

theorem read_damaged (z : (p.floor (n+1)).S) (good : z.2.1.kind = .vac → z = Upper.vacancy (p.lev n).next (Upper.aux (p.lev n) (p.slots n)))
    (clean : encoded ok v' z) (damage : burst 21 2 v v') :
    letter (wires p n ok room).reader.tracks v = z := by
  have a : Nineteen.close (utilPacket p n ok) v (scalarInput (p.lev n) r z) := by
    have w := damaged_header ok damage
    rw [show _ = _ from clean] at w
    exact w
  exact (letter_close (wires p n ok room).reader.tracks
    (g:=fun _ => emptyPacket (p.lev n) r) a (dummy ok v)).trans (roundTrip ok room z good)

end Ribbon
end
end Gacs.Paper.Frontier
