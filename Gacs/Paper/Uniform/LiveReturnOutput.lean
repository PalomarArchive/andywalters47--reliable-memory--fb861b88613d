module

public import Gacs.Paper.Uniform.LiveReturnRestore

/-! §19.11. Compare the real successive array with the
payload projection of the same upper machine's actual output.
Its header may differ from the symbolic command wrapper. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.ReadBack
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Repair Recover
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}


variable {g : TableAt}  {q : Task} {L : Place} {f : ℕ → Act}
    {r r₀ r₁ n₀ n₁ n₂ : ℕ} {y : Wave.Triple s}

def oldPack (y : Wave.Triple s) :=
  Twenty.bulk (Upper.alphabet s.next.next (Upper.aux s.next (slots Access.fixed s.next)))
    (Upper.project s.next (slots Access.fixed s.next)) y

def upperPiece (v : Literal p m) (y : Wave.Triple s) (q : Piece s.next) :=
  (Upper.project s.next (slots Access.fixed s.next)
    (Table.output (machine v) (task y))).2 (payloadAt q)

theorem receiveOnly (b : Bus s) (o : Orders) (a x : Strong.Word b.count)
    (u : Ten.Input (Packets s b.packet)) (q : Piece s) :
    (Twenty.execute (expected b x o) u).2 (payloadAt q) = (expected b a o).receive u q := by
  refine (Fin.append_left _ _ q).trans ?_
  simp only [Command.receive,Command.posted,Command.offer,expected]

set_option maxRecDepth 3000 in
set_option maxHeartbeats 750000 in
theorem output (fund : Funded v (task y)) (legal : Table.clean (task y))
    (alive : Boot.live (task y)) (q : Piece s.next) :
    upperPiece v y q = (targetOrder v y).receive (oldPack y) q := by
  let z := task y
  have remains := (Control.with_result z.old z.old.center.2.result).remains alive
  rw [Control.put_kind] at remains
  have eq := (v.command (extra m) (suffix m) z (nextShape fund) remains alive.1).2
  have act : Upper.project _ _ (Table.output (machine v) z) =
      Twenty.execute ((z.slots.bus z.bottom).command (v.out (extra m) (suffix m) z))
        (oldPack y) :=
    (machine v).correct calls z.bottom z.slots z.data legal
  rw [eq] at act
  change (Upper.project z.bottom z.slots (Table.output (machine v) z)).2 (payloadAt q) = _
  rw [act]
  exact receiveOnly (z.slots.bus z.bottom) (p.call z.blur).effect.orders
    (Instruction.word (simulated s.next (utility s.next.next)) (Wave.intended v y)) _ (oldPack y) q

variable (codec : Writing p s) (mode : p.mode = .guarded)
    (fund : ∀ y : Wave.Triple s, Funded v (task y))
    (u : UpperRow s) {paint : Bool} (ok : honest u paint) (coins : ℕ → ℤ → Bool)
    (spare : Extra s) (room : Slot.boxes ≤ mailCount s) (root : Turn.seat s.next x = 0)

include codec mode fund ok room root

theorem physicalResult (q : Piece s.next) :
    Repair.field v (seed u paint coins (placedData u spare)) x (finishAt s p) q =
      upperPiece v (triple u x) q := by
  let y := triple u x
  let d := seed u paint coins (placedData u spare)
  have r := readBy mode codec room u paint coins fund ok (placedData u spare)
  have h : Colonies v d := fun k z => ⟨triple u k,r k z⟩
  have g := valid u ok root
  have orig (a : Piece s.next) : Repair.field v d x (done s p) a =
      (oldPack y).center (payloadAt a) :=
    (toStart h (r x root) mode codec room a).trans
      (everyPacket v u paint coins (mailData u spare) a root)
  have mail (j : Box s.next) : tray v d x (done s p) Slot.util (baseAt j) =
      (oldPack y).center (mailAt j) :=
    allDrawers (root:=root) mode codec room u paint coins spare fund ok none j
  have post (j : Box s.next) : onWire v y d x (done s p) j =
      (targetOrder v y).posted (oldPack y) j := by
    unfold onWire Command.posted
    cases (targetOrder v y).offer j with
    | none => exact mail j
    | some l => exact orig l
  refine (restored h (r x root) mode codec room q).trans ?_
  rw [output (fund _) g.1 g.2]
  change readValue v y d x q = (targetOrder v y).receive (oldPack y) q
  unfold readValue Command.receive
  cases (targetOrder v y).fromMail with
  | none => exact orig q
  | some z =>
    rcases z with ⟨l,j⟩
    by_cases e : q = l
    · simp only [ite_eq_left e];exact post j
    simp only [ite_eq_right e];exact orig q


end
end Gacs.Paper.Uniform.Live.Systematic.ReadBack
