module

public import Gacs.Paper.Uniform.LiveCleanEntry

/-! §§19.7, 19.11–12. All systematic components at the
same actual date, including Rand, determine the output of the
literal upper rule on the same triple. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Clean
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Repair Recover ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N k : ℕ}


def oneStep (v : Literal p m) (coin : Bool) (y : Wave.Triple s) : Letter s :=
  (coin,Table.output (machine v) (task y))

theorem oneStep_rule (v : Literal p m) (coin : Bool) (y : Wave.Triple s) :
    oneStep v coin y =
  (coin,Upper.tr s.next (slots Access.fixed s.next) ((machine v).rules Template.calls)
    (settings s.next (slots Access.fixed s.next)) y) := rfl

variable (u : UpperRow s) {paint : Bool} (ok : honest u paint) (root : Turn.seat s.next x = 0)
    (codec : p.codec = wires) (mode : p.mode = .guarded)
    (fund : ∀ y : Wave.Triple s, Funded v (task y))
    (coins : ℕ → ℤ → Bool) (spare : Extra s)
    (room : Slot.boxes ≤ mailCount s)
include codec mode fund ok root

set_option maxRecDepth 3000 in
set_option maxHeartbeats 500000 in
theorem atFinish :
    scan room ((seed u paint coins (placedData u spare)).line v (Rest.common s.next)) x =
      information (oneStep v (coins (Draw.first p s.next) x) (triple u x)) := by
  rw [samples]
  let new := Table.output (machine v) (task (triple u x))
  have narrow : (fun j : Draw.Strip s =>
      ((seed u paint coins (placedData u spare)).memo v x (Rest.common s.next) j.val).narrow 2) =
      Desk.narrow (s:=s.next) (a:=slots Access.fixed s.next)
        (coins (Draw.first p s.next) x, new) :=
    settles codec mode fund ok coins (placedData u spare) x root
  have broad := join (a := (Upper.project s.next (slots Access.fixed s.next) new).2)
    (Drawer.stack u ok root (.inl codec) mode fund coins spare room)
    (Drawer.mail u ok root (.inl codec) mode fund coins spare room)
  exact congrArg₂ Prod.mk narrow broad


end
end Gacs.Paper.Uniform.Live.Systematic.Clean
