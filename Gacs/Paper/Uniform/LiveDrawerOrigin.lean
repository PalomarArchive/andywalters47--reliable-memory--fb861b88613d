module

public import Gacs.Paper.Uniform.LiveDrawerVote

/-! §19.11. Bind all original sources to the actual masked upper
triple. This is for full tilings with a live upper letter at each
colony root, so the neighbor's projected data are visible. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Drawer
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Repair Recover ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N k : ℕ}


variable (u : UpperRow s) {paint : Bool} (ok : honest u paint) (root : Turn.seat s.next x = 0)

include ok root in
theorem visible (side : Option Bool) (j : Box s.next) :
    Command.source (oldPack (triple u x)) (side,j) = drawer u (rootAt s.next x side) j := by
  cases side with
  | none => rfl
  | some b =>
    let L := Upper.alphabet s.next.next (Upper.aux s.next (slots Access.fixed s.next))
    have a : L.present (triple u x).center := (ok x root).1.1
    have e : Fourteen.seenLetter L ((triple u x).side b) := (ok _ (peer_root root b)).1
    change (Upper.project s.next (slots Access.fixed s.next)
      (L.det ((Fourteen.ports L (triple u x)).side b))).2 (mailAt j) = _
    rw [(Fourteen.unchanged L (triple u x) b a e).1]
    rfl

variable (codec : Writing p s) (mode : p.mode = .guarded)
    (fund : ∀ y : Wave.Triple s, Funded v (task y))
    (coins : ℕ → ℤ → Bool) (spare : Extra s)
    (room : Slot.boxes ≤ mailCount s)
include codec mode fund ok room root

theorem initial :
    Original v (seed u paint coins (placedData u spare)) x (done s p) (triple u x) := by
  let d := seed u paint coins (placedData u spare)
  have r := readBy mode codec room u paint coins fund ok (placedData u spare)
  have h : Colonies v d := fun k z => ⟨triple u k,r k z⟩
  constructor
  · intro a
    rcases a with ⟨side,j⟩
    exact (allDrawers (root:=root) mode codec room u paint coins spare fund ok side j).trans
      (visible u ok root side j).symm
  intro q
  exact (toStart h (r x root) mode codec room q).trans
    (everyPacket v u paint coins (mailData u spare) q root)

theorem issued (j : Box s.next) :
    drawerNow v (seed u paint coins (placedData u spare)) x (Rest.common s.next) j =
      selectedWord v (triple u x) j := by
  have r := readBy mode codec room u paint coins fund ok (placedData u spare)
  have h : Colonies v (seed u paint coins (placedData u spare)) := fun k z => ⟨triple u k,r k z⟩
  exact delivered h (r x root) mode codec room (initial u ok root codec mode fund coins spare room) j


end
end Gacs.Paper.Uniform.Live.Systematic.Drawer
