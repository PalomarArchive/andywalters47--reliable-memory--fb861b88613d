module

public import Gacs.Paper.Uniform.LiveBandPhysical

/-! §19.5. Every physical payload check in the first common output row is the installed encoding of the corresponding upper update. The incoming payload data are supplied. The incoming high boxes may be arbitrary. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Bands
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z r : ℕ} {y : Wave.Triple s}


open Systematic.Recover
variable (u : UpperRow s) {paint : Bool} (live : honest u paint) (root : Turn.seat s.next x = 0)
    (ok : Height.Scale s.plan r) (codec : p.codec = Syntax.program)
    (setup : p.setup = 305) (mode : p.mode = .guarded)
    (fund : ∀ y : Wave.Triple s, Funded v (task y))
    (coins : ℕ → ℤ → Bool) (spare : Extra s)
    (room : Slot.boxes ≤ mailCount s)
include ok codec setup mode fund live room root

theorem packet (q : Piece s.next) :
    image s.next r (stored v (seed u paint coins (placedData u spare)) x (Rest.common s.next) q) =
      canonical s.next ok (upperPiece v (Systematic.triple u x) q) := by
  have cd : Writing p s := .inr ⟨codec,setup,r,ok⟩
  have g := readBy mode cd room u paint coins fund live (placedData u spare)
  have h : Colonies v (seed u paint coins (placedData u spare)) := fun k z => ⟨Systematic.triple u k,g k z⟩
  rw [produced h (g x root) mode setup room ok codec q,
    Drawer.stack u live root cd mode fund coins spare room q]


end
end Gacs.Paper.Uniform.Live.Parity.Bands

