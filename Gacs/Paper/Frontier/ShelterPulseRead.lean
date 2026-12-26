module

public import Gacs.Paper.Frontier.ShelterPulseGoal

/-! The actual fourth decoder job writes the final random coordinate,
including on arbitrary staging words. It need not decode a legal control. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Six
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Access Live.Parity Live.Parity.Height Live.Recover
open scoped Classical
noncomputable section
set_option maxRecDepth 3400
set_option maxHeartbeats 1100000
variable {D : Design} {δ : ℝ} {j : Stage D δ} {e : j.RecoveryWindow}
  {s : Level} {r : ℕ}

def chosen (room : Ribbon.Room s r) (x : Plane) :=
  Ribbon.corrected room Slot.buffer x (lastPin s)

theorem readBack (ok : Scale s.plan r) (room : Ribbon.Room s r) {x : Parity.Trace}
    (run : readJob s x) : bit s x = chosen room (x 0) := by
  have k := Ribbon.readerJob (l:=Slot.buffer) (x:=x) (d:=Recover.Receiver.out resultSlot)
    (t:=0) ok room run (by decide) (lastPin s)
  rw [zero_add] at k
  apply k.trans
  unfold Ribbon.normalized Ribbon.readBand
  refine (congrFun (Ribbon.issuedHeader s (Ribbon.Solo s) (Ribbon.corrected room Slot.buffer (x 0)) (WidthZero.empty s)).symm (lastPin s)).trans ?_
  unfold Ribbon.rewriteHead lastPin
  rw [Fin.append_right]
  rfl

theorem extracted (ok : Scale s.plan r) (room : Ribbon.Room s r) {x : Plane} {b : Bool}
    (near : apart 4 (saved s r x) (coded ok b)) : chosen room x = b := by
  have d : RS.Wire.decode (n:=checks s) (t:=4) (saved s r x) =
      Recover.single (impulse s r b) := by
    rw [RS.Wire.decode_exact (header_room s ok)]
    exact RS.binary_corrects _ (header_room s ok) _ _ near
  let a : Ribbon.Index s r := Fin.castLE room (lastPin s)
  have q := congrFun (congrFun d (Ribbon.cell a).1) (Ribbon.cell a).2
  refine q.trans ?_
  change Ribbon.point (impulse s r b) a = b
  rw [impulse,Ribbon.point_pins,ite_eq_left (show a.val = (lastPin s).val by rfl)]

#print axioms readBack
#print axioms extracted

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Six
