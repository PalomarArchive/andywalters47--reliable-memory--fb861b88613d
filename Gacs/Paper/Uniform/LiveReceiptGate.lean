module

public import Gacs.Paper.Uniform.LiveAction

/-! §18.1. Tests for the actual receiving register at the addressed cell.
Compare signed addresses before converting to storage ordinals. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Access
open Twelve Template
open scoped Classical
noncomputable section

variable (m : ℕ)

def peerSigned (k : Bool) : Test m 66 (fun x => 0 ≤ (side k x).head.addr) :=
  Form.use (((Signed.lit 0).le (headIn (some k)).addr).rename (by
    intro x
    dsimp only
    simp only [(sensed k x.blur).1,seen]
    split <;> split <;> first | rfl | contradiction))

def peerIndex (k : Bool) : Form m 63 (fun x => (side k x).head.addr.toNat) :=
  Form.use ((headIn (some k)).addr.toNat.rename (by
    intro x
    rw [(sensed k x.blur).1,seen]
    rfl))

def peerEq {u : Sample → ℕ} (k : Bool) (z : Form m 88 u) :
    Test m 93 (fun x => (side k x).head.addr = (u x:ℤ)) :=
  Test.adjust (Test.both ((peerSigned m k).widen)
    (((peerIndex m k).widen).eq z)) (by intro x _;omega)

def observedEnd {c : Sample → Face} {u : Sample → Letter} (a : Packet m 88 u)
    (pos : Test m 93 (fun x => (c x).addr = ((a.data x).target:ℤ))) :
    Flag m 95 (fun x => atReceipt (c x) (u x)) :=
  (Flag.both a.seen.widen (Test.flag pos).widen).change (by
    intro x _
    dsimp only
    rcases a.exact x with h|h <;> rw [h] <;> rfl)

def endingAhead (md : Reading) (k l : Bool) (f : Field) :
    Flag m 96 (fun x => nextReceipt x.s md (pre x) k l f) := by
  let a := fromFront m k l f
  let leg := Flag.either (Flag.bit l) (pick m k (fun e => match e with
    | .touching | .extended => true
    | _ => false))
  let ok := Flag.both (Flag.bit (md == .guarded)) leg
  let atEnd := observedEnd m (c:=fun x => (side k x).head) a (peerEq m k a.tag.target)
  exact Flag.both ok.widen atEnd

def endingHere (md : Reading) (k l : Bool) (f : Field) :
    Flag m 96 (fun x => oldReceipt md (pre x) k l f) := by
  let a : Packet m 88 (fun x => (current x).old.rack k l f) := (channel m .center k l f).widen
  let ok := Flag.both (Flag.bit (m:=m) (d:=1) (md == .guarded)) (Flag.bit l)
  let atEnd := observedEnd m (c:=fun x => (current x).head) a (atColumn a.tag.target)
  exact Flag.both ok.widen atEnd

end
end Gacs.Paper.Uniform.Live.Access

