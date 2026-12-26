module

public import Gacs.Paper.Uniform.LiveReceiptGate

/-! I → F. The Move-mail choice is a literal computation
on the old sending and receiving stamps, the two true
neighbor edges, and the current signed address. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Access
open Twelve Template
open scoped Classical
noncomputable section

variable (m : ℕ)
def issuedTag (f : Field) : Tag m 66 (fun x => issued (current x).head f) := by
  refine ⟨(ordinal m).widen,(ordinal m).widen,(age m).widen,?_,Flag.bit false⟩
  cases f
  · exact Flag.bit false
  · exact (Form.use (m := m) (f := fun x => (current x).head.doomed.toNat)
      (headIn none).doomed).widen
  · exact (fresh m).widen
  · exact Flag.bit false
  exact Flag.bit false

def stay (k l : Bool) (f : Field) (x : Sample) := (current x).old.rack k l f

def localTag (k l : Bool) (f : Field) : Packet m 88 (stay k l f) :=
  (channel m .center k l f).widen

def confirm (k l : Bool) (f : Field) :
    Flag m 103 (fun x => ack x.s (pre x) k l f ((localTag m k l f).data x)) :=
  Packet.same (fromFront m k l f).widen
    (Packet.given (decorate m (localTag m k l f).tag k))

def openAt (md : Reading) (k l : Bool) (f : Field) (x : Sample) :=
  match stay k l f x with
  | none => true
  | some a => ack x.s (pre x) k l f a ||
      ((md == Reading.literal || l) && decide ((current x).head.addr = a.target))

def approved (md : Reading) (k l : Bool) (f : Field) :
    Flag m 107 (openAt md k l f) := by
  let t := localTag m k l f
  let atDst := Test.flag (atColumn t.tag.target)
  let localAck := Flag.both (Flag.bit (md == Reading.literal || l)) atDst
  let ackTag := Flag.either (confirm m k l f) localAck.widen
  let a := Flag.choose (Flag.yes t.seen).widen ackTag (Flag.bit true)
  exact Form.change a (by
    intro x _
    dsimp only
    rw [openAt]
    rcases t.exact x with h|h <;> rw [h] <;> rfl)

def endpoint (k : Bool) : Form m 92 (fun x => (Live.endAddr x.s k).toNat) := by
  cases k
  · exact Form.const 0
  let q : Form m 1 (fun x => x.s.Q) := Form.use sizeQ
  exact (q.sub (Form.const 1)).widen.change (by intro x _; simp [Live.endAddr])

def atBoundary {u : Sample → Letter} (k : Bool) (z : Packet m 92 u) :
    Flag m 100 (fun x => (u x).any fun w =>
      !w.adj && w.origin == (Live.endAddr x.s k).toNat &&
        w.target == (Live.endAddr x.s k).toNat) := by
  let n := endpoint m k
  let same := Flag.both (Flag.neg z.tag.adj).widen (z.tag.origin.same n)
  let test := Flag.both same (z.tag.target.same n).widen
  exact (z.widen (e := 98)).any (fun x w => !w.adj &&
    w.origin == (Live.endAddr x.s k).toNat && w.target == (Live.endAddr x.s k).toNat) test

def consecutive {u v : Sample → Letter} (md : Reading) (k : Bool)
    (a : Packet m 88 u) (b : Packet m 92 v) :
    Flag m 102 (fun x => Live.relayPair x.s md (current x).head k (u x) (v x)) :=
  let guard := Flag.both (Flag.bit (md == Reading.guarded)) (Flag.neg (member m))
  Flag.both (Flag.both guard.widen (atBoundary m k a.widen))
    (atBoundary m (!k) b).widen

def shifted (md : Reading) (k l : Bool) (f : Field) :
    Action m 114 (fun x => Live.move x.s md (pre x) k l f) := by
  let t := localTag m k l f
  let r := inFrom m k l f
  let hh := legal md k l k t
  let order := Flag.either (Packet.inOrder k t (fromFront m k l f)) (endingAhead m md k l f)
  let okOrder := Flag.either order.widen (consecutive m md k t (fromFront m k l f).widen)
  let bad := Flag.neg (Flag.both hh.widen okOrder)
  let ok := Flag.both (legal md k l k r).widen (approved m md k l f)
  let rear := Flag.either (Packet.inOrder (!k) t.widen r) (endingHere m md k l f).widen
  let ready := Flag.both (Flag.both ok (legal md k l (!k) t).widen)
    (Flag.either rear (consecutive m md (!k) t r)).widen
  let src := Action.orClear r (picked m k l f).widen
  exact Action.choose (Flag.yes bad).widen Action.clear
    (Action.choose (Flag.yes ready) (src.widen (n := 110)) Action.keep)

end
end Gacs.Paper.Uniform.Live.Access

