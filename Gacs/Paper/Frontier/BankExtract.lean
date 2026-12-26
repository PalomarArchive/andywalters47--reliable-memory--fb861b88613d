module

public import Gacs.Paper.Frontier.RecoverPending
public import Gacs.Paper.Frontier.RecoverEncode

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Banks
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Parity Live.Parity.Height
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 3800
set_option maxHeartbeats 1100000


namespace Single
open Live.Recover
variable {s : Level} {r : ℕ}
def lastPin (s : Level) : Fin (Recover.panel s Access.fixed) :=
  Fin.natAdd (Binary.width s.next+(Ribbon.Solo s).utility) 0

def saved (s : Level) (r : ℕ) (x : Plane) :=
  Ribbon.wordAt (checks s) (degree s r) Slot.buffer x

def impulse (s : Level) (r : ℕ) (b : Bool) : Ribbon.ScalarData s r :=
  Ribbon.pins fun i => if i.val = (lastPin s).val then b else false

def coded (ok : Scale s.plan r) (b : Bool) :=
  (RS.binaryCode (n:=checks s) (t:=4) (degree s r) (header_room s ok)).encode
    (Recover.single (impulse s r b))

def readJob (s : Level) (x : Parity.Trace) :=
  Plays (carrierWidth s) x 0 (Ribbon.duration s (Recover.panel s Access.fixed))
    (Ribbon.decoder s (Recover.panel s Access.fixed) Slot.buffer (Recover.Receiver.out resultSlot))

def bit (s : Level) (x : Parity.Trace) :=
  x (Ribbon.duration s (Recover.panel s Access.fixed)) (lastPin s).val (Live.low resultSlot)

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


end Single

end
end Gacs.Paper.Frontier.WorkBand.Banks
