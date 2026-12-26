module

public import Gacs.Paper.Uniform.LiveDrawerOrigin

/-! §§19.11–12. All auxiliary mail slots, not just the
payload visits, are the slots of the same upper update. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Drawer
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Repair Recover ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N k : ℕ}


variable {r n₀ n₁ n₂ n₃ : ℕ} {y : Wave.Triple s} {side : Option Bool}

def upperMail (v : Literal p m) (y : Wave.Triple s) (q : Box s.next) :=
  (Upper.project s.next (slots Access.fixed s.next)
    (Table.output (machine v) (task y))).2 (mailAt q)

theorem sentOnly (b : Bus s) (o : Orders) (a x : Strong.Word b.count)
    (u : Ten.Input (Packets s b.packet)) (q : Box s) :
    (Twenty.execute (expected b x o) u).2 (mailAt q) = (expected b a o).sent u q := by
  refine (Fin.append_right _ _ q).trans ?_
  simp only [Command.sent,Command.offer,expected]

set_option maxRecDepth 3000 in
set_option maxHeartbeats 750000 in
theorem outputMail (fund : Funded v (task y)) (legal : Table.clean (task y))
    (alive : Boot.live (task y)) (q : Box s.next) :
    upperMail v y q = (targetOrder v y).sent (oldPack y) q := by
  let z := task y
  have remains := (Control.with_result z.old z.old.center.2.result).remains alive
  rw [Control.put_kind] at remains
  have eq := (v.command (extra m) (suffix m) z (nextShape fund) remains alive.1).2
  have act : Upper.project _ _ (Table.output (machine v) z) =
      Twenty.execute ((z.slots.bus z.bottom).command (v.out (extra m) (suffix m) z))
        (oldPack y) :=
    (machine v).correct Template.calls z.bottom z.slots z.data legal
  rw [eq] at act
  change (Upper.project z.bottom z.slots (Table.output (machine v) z)).2 (mailAt q) = _
  rw [act]
  exact sentOnly (z.slots.bus z.bottom) (p.call z.blur).effect.orders
    (Instruction.word (simulated s.next (utility s.next.next)) (Wave.intended v y)) _ (oldPack y) q


variable (u : UpperRow s) {paint : Bool} (ok : honest u paint) (root : Turn.seat s.next x = 0)
    (codec : Writing p s) (mode : p.mode = .guarded)
    (fund : ∀ y : Wave.Triple s, Funded v (task y))
    (coins : ℕ → ℤ → Bool) (spare : Extra s)
    (room : Slot.boxes ≤ mailCount s)
include codec mode fund ok room root

theorem mail (j : Box s.next) :
    drawerNow v (seed u paint coins (placedData u spare)) x (Rest.common s.next) j =
      upperMail v (triple u x) j := by
  have g := valid u ok root
  exact (issued u ok root codec mode fund coins spare room j).trans
    (outputMail (fund _) g.1 g.2 j).symm

theorem stack (q : Piece s.next) :
    physical v (seed u paint coins (placedData u spare)) x (Rest.common s.next) q =
      upperPiece v (triple u x) q := by
  have g := readBy mode codec room u paint coins fund ok (placedData u spare)
  have h : Colonies v (seed u paint coins (placedData u spare)) := fun k z => ⟨triple u k,g k z⟩
  exact (commonPiece h (g x root) mode codec room q).trans
    (physicalResult codec mode fund u ok coins spare room root q)


end
end Gacs.Paper.Uniform.Live.Systematic.Drawer
