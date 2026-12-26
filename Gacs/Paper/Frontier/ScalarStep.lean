module

public import Gacs.Paper.Frontier.ReadDamaged

/-! §§19.3–5. At each simulated site projection preserves the current scalar inputs on arbitrary raw letters. A paper damage mark with Rand set remains bad even though some arbitrary vacant inputs do not. -/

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


open WidthZero

theorem factorData (z : Upper.Raw s (Physical.slots s)) :
    Table.data .center (Turn.Powered.view (s:=s) (a:=Solo s)
      (fun _ => letter s (Physical.slots s) z) 0) =
    Table.data .center (Turn.Powered.view (s:=s) (a:=Physical.slots s) (fun _ => z) 0) := by
  exact congrArg Nat.ofBits (keep_utility (s:=s) (a:=Physical.slots s) z.2.2)

theorem scalarMemory (z : Upper.Raw s (Physical.slots s)) :
    (Access.current (Turn.Powered.view (s:=s) (a:=Solo s)
      (fun _ => letter s (Physical.slots s) z) 0)).old =
    (Access.current (Turn.Powered.view (s:=s) (a:=Physical.slots s) (fun _ => z) 0)).old := by
  let x := Turn.Powered.view (s:=s) (a:=Solo s)
    (fun _ => letter s (Physical.slots s) z) 0
  let y := Turn.Powered.view (s:=s) (a:=Physical.slots s) (fun _ => z) 0
  have data : Table.data .center x = Table.data .center y := factorData z
  have panel : Access.panel .center x = Access.panel .center y := by
    funext u b
    simp only [Access.panel,Eval.panel,Eval.rest,Eval.oldTrack,Table.atPort,data]
  have inner : Access.inner .center x = Access.inner .center y := by
    rw [Access.inner,Access.inner,data]
    rfl
  change Store.load s.next (Access.panel .center x) (Access.inner .center x) =
    Store.load s.next (Access.panel .center y) (Access.inner .center y)
  rw [panel,inner]

theorem scalarObservation (p : Tower) (n : ℕ) (z : Upper.Raw (p.lev n) (Physical.slots (p.lev n))) :
    (atSite p (n+1) (letter _ _ z)).narrow =
    (Access.current (Turn.Powered.view (s:=p.lev n) (a:=Physical.slots (p.lev n))
      (fun _ => z) 0)).old.narrow :=
  congrArg Memory.narrow (scalarMemory z)

theorem fault_kept (p : Tower) (n : ℕ) (W : Wires p n) :
    letter (p.lev n) (Physical.slots (p.lev n))
      (true,Control.blankData _,fun _ => false) = W.reader.tracks.fault :=
  Prod.ext rfl (Prod.ext rfl (keep_zero _ _))



end Ribbon
end
end Gacs.Paper.Frontier

