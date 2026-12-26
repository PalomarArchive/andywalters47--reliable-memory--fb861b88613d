module

public import Gacs.Paper.Uniform.LiveDrawerGate

/-! §19.11. A pointwise instruction on the three physically
occupied input slots produces exactly its result bit. All low
coordinates are genuine finite box indices. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Drawer
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Repair Recover ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}


open Strong (Word)

def inputs (room : Slot.boxes ≤ mailCount s) (k : ℕ) : Box s :=
  lower room (b:=Slot.toUpdate (k%3)) (by unfold Slot.toUpdate;omega)

theorem validSlot (room : Slot.boxes ≤ mailCount s) (e : k < 3) :
    (inputs room k).val = loadSlot k := by
  unfold inputs lower loadSlot
  simp only [Nat.mod_eq_of_lt e]

theorem selected (room : Slot.boxes ≤ mailCount s) (e : k < 3) :
    Orders.source s (none,loadSlot k) = some (none,inputs room k) := by
  rw [← validSlot room e]
  exact sourceBox _

def actualBank (room : Slot.boxes ≤ mailCount s) {w : ℕ}
    (u : Ten.Input (Packets s w)) (k : ℕ) := u.center (mailAt (inputs room k))

theorem emit (B : Bus s) (v : Word B.count) (u : Ten.Input (Packets s B.packet)) (o : Orders)
    {op : Act} {z : Word B.packet}
    (room : Slot.boxes ≤ mailCount s) (clear : o.put = none)
    (take : Mail.code o Slot.updated false = (none,op))
    (ev : Evaluates (actualBank room u) op z) :
    (Live.expected B v o).sent u (lower room (b:=Slot.updated) (by decide)) = z := by
  have f := Prod.mk.inj take
  rw [Command.sent,noOffer B v o _ (by simp [without,clear])]
  let j := lower room (b:=Slot.updated) (by decide)
  have a : o.move j.val = none := f.1
  have b : o.action j.val = op := f.2
  change (match (Live.expected B v o).peer j with
    | some (d,m) => u.side d (mailAt m)
    | none => ((Live.expected B v o).localOp j).run (u.center (mailAt j)) (Command.source u)) = z
  simp only [Live.expected,a,b]
  cases ev <;>
    simp only [Orders.gate, selected room (k:=0) (by decide),selected room (k:=1) (by decide),
      selected room (k:=2) (by decide)] <;> rfl


end
end Gacs.Paper.Uniform.Live.Systematic.Drawer
