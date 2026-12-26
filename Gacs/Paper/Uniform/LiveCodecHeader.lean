module

public import Gacs.Paper.Uniform.LiveDrawerStock
public import Gacs.Paper.Uniform.LiveParityIssuedHeader

/-! §19.11. Every low bit of the voted candidate is traceable to the full encode on the actual last window, including a drawer at the end of the layout. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}


namespace Drawer
open Repair ReadBack
variable {r r₀ : ℕ} {root : Turn.seat s.next x = 0} {y : Wave.Triple s}
    (h : Colonies v d) (reads : TwoReads v d root y)
    (md : p.mode = .guarded) (cap : Slot.boxes ≤ mailCount s)
    (ok : Parity.Height.Scale s.plan r₀) (codec : p.codec = Parity.Syntax.program)
    (setup : p.setup = 305)
    (run : PaidPass v y n r) (e : r < 3)

open Parity.Pulse.BusRun
include h reads md setup ok codec e in
/-- The pass must be the one the calendar pays for, since the protected arm is aligned with it. -/
theorem reencoding (onStage : n = stageAt s p r) :
    callsAt v d x (n+afterRead (bench p s))
      (Parity.Pulse.BusRun.head s.next .complement (whole resultSlot) (Slot.vote r)) := by
  subst onStage
  exact Parity.Pulse.BusRun.put h reads md setup ok codec ⟨r,e⟩

include h reads md setup cap ok codec e
theorem reencoded (onStage : n = stageAt s p r) (pos : Repair.enough s.next z) :
    tray v d x (n+afterRead (bench p s)+(bench p s).code) (Slot.vote r) z =
      tray v d x (n+afterRead (bench p s)) resultSlot z := by
  have hit := reencoding h reads md ok codec setup e onStage
  have l : Slot.vote r < 30 := by unfold Slot.vote;omega
  have b : (bench p s).code = Parity.Pulse.fee s.next := by unfold bench visitAt;rw [setup];rfl
  rw [b]
  apply congrArg (Fabric.gather s.next)
  funext j k
  rw [lowBits cap l,lowBits cap (by decide : resultSlot < 30)]
  exact Parity.Warp.checkLow reads.cost cap ok codec (by decide : resultSlot < 30) l hit
    (Int.ofNat_lt.mp (subcolumn pos j).2) (.wide k)

end Drawer


end
end Gacs.Paper.Uniform.Live.Systematic

