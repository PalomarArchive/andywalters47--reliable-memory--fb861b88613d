module

public import Gacs.Paper.Uniform.LiveSealGate
public import Gacs.Paper.Uniform.LiveRackTerm23
public import Gacs.Paper.Uniform.LiveDispatch

/-! I → F. Algorithm 18.4 and the concurrent movement
determine each outgoing codeword. The receiver address
never substitutes for acknowledgment of one's own post. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Access
open Twelve Template
open scoped Classical
noncomputable section

variable (m : ℕ) (md : Reading) (k : Bool) (f : Field)

def unseen {u : Sample → Letter} (v : Packet m 94 u) :
    Flag m 95 (fun x => (u x).isNone) :=
  (Flag.neg v.seen).change (by intro x _; dsimp only; cases u x <;> rfl)

def gapFree : Flag m 101 (fun x => Live.turnFree x.s md (pre x) k f) := by
  let back := unseen m (Packet.widen (inFrom m k false f))
  let front := unseen m (Packet.widen (fromFront m k false f))
  let ok := Flag.either front.widen (endingAhead m md k false f)
  exact Flag.either (Flag.bit (md == Reading.literal)) (Flag.both back.widen ok)

def beginning : Flag m 104 (fun x =>
    ((current x).head.addr == Live.endAddr x.s k && Live.turnFree x.s md (pre x) k f) ||
      (forward x.s (pre x) k false f).any (fun q => (q.target:ℤ) == (current x).head.addr + dir k)) := by
  let a := fromFront m k false f
  let b := next k a.tag.target
  exact Flag.either (Flag.both (last m k).widen (gapFree m md k f))
    ((Packet.widen a (e := 94)).any (fun x q => (q.target:ℤ) == (current x).head.addr + dir k)
      b.widen).widen

def disabled : Flag m 71 (fun x =>
    !(current x).head.member || decide (x.s.growing ≤ (current x).head.age) ||
      (md == Reading.literal && f == .pay)) :=
  let a := Form.le ((Form.use (m := m) (f := fun x => x.s.growing) growing).widen) (age m)
  (Flag.either (Flag.either (Flag.neg (member m)) (Test.flag a).widen)
    (Flag.bit (md == Reading.literal && f == .pay))).widen

/-- Test the unrolled final stamp, using the wire direction, not an
extra bit supplied by the instruction. -/
def continues : Flag m 94 (fun x =>
    (((localTag m k false f).data x).target:ℤ) != Live.endAddr x.s (!k)) := by
  let v := (localTag m k false f).tag.target
  cases k with
  | false =>
    let q : Form m 1 (fun x => x.s.Q) := Form.use sizeQ
    exact (Flag.neg (v.same (q.sub (Form.const 1)).widen)).widen.change (by
      intro x _
      have h := (stages x.s).1
      apply congrArg Bool.toNat
      apply Bool.eq_iff_iff.mpr
      simp [Live.endAddr]
      omega)
  | true =>
    exact (Flag.neg (v.same (Form.const 0))).widen.change (by
      intro x _
      apply congrArg Bool.toNat
      apply Bool.eq_iff_iff.mpr
      simp [Live.endAddr])

def lease : Flag m 106 (fun x =>
    Live.reserveHead x.s md (pre x) k f ((localTag m k false f).data x)) := by
  let q : Form m 1 (fun x => x.s.Q) := Form.use sizeQ
  let band := (Form.mul (Form.const 2) q).widen (e := 88)
  let t := (localTag m k false f).tag.posted
  let a := (age m).widen (e := 88)
  let recent := Test.flag (a.widen.le (t.add band))
  let close := Test.flag (t.widen.le (a.add band))
  let empty := unseen m (Packet.widen (inFrom m k false f))
  let loc := Flag.both (Flag.bit (md == Reading.guarded)) (last m k)
  let body := Flag.both (Flag.both loc.widen (continues m k f)) empty
  exact Flag.both (Flag.both (Flag.both body.widen (confirm m k false f)) recent.widen)
    close.widen

theorem occupied (b c r : Bool) (x : Mutation) :
    (if b then x else if c || r then if c then Mutation.clear else Mutation.keep else x) =
    (if b then none else if c then some Mutation.clear else if r then some Mutation.keep else none).getD x := by
  cases b <;> cases c <;> cases r <;> rfl

theorem priority (b c : Bool) (x y : Mutation) :
    (if b then x else if c then y else x) =
    (if b then none else if c then some y else none).getD x := by
  cases b <;> cases c <;> rfl

def sending :
    Action m 120 (fun x => Live.edit x.s md (pre x) k false f) := by
  let t := localTag m k false f
  let v := shifted m md k false f
  let ack := Flag.both
    (Flag.both (atSlot t.tag.origin) (last m (!k)).widen).widen (confirm m k false f)
  let done := Flag.either ack.widen (lease m md k f)
  let stop := Action.choose ((Flag.yes ack).widen (e := 112)) Action.clear Action.keep
  let clear := Action.choose (Flag.yes done).widen stop v
  let start := Action.choose (Flag.yes (beginning m md k f)).widen
    (Action.post (issuedTag m f).widen) v
  let first := Action.choose (Flag.yes t.seen).widen clear start
  let a := Action.choose (Flag.yes (disabled m md f)).widen v.widen first
  exact a.rename (by
    intro x
    rcases t.exact x with h|h
    all_goals
      dsimp only [stay,current] at h
      simp only [Live.edit,Live.post,pre,ports,View.card,stay,current,h,
        Option.isSome_none,Option.isSome_some,Bool.false_eq_true,↓reduceIte,Bool.not_false]
      first | exact priority _ _ _ _ | exact occupied _ _ _ _)

def edit (l : Bool) :
    Action m 120 (fun x => Live.edit x.s md (pre x) k l f) := by
  cases l
  · exact sending m md k f
  exact (shifted m md k true f).widen

def stages (k l : Bool) (f : Field) :
    Packet m 122 (fun x => sent x.s md (pre x) k l f) :=
  (edit m md k f l).finish (localTag m k l f).widen

/-- The stored mail for either reading. -/
def rackOf (md : Reading) (x : Sample) : Rack :=
  if md == .guarded then Deck23.rack x.s (looks (input x)) (same x) else fencedRack x.s md (pre x)

theorem rackOf_call (p : Plan) (x : Sample) : (p.call x).effect.mail.rack = rackOf p.mode x := by
  rw [reply]; rfl

def rackBy : (md : Reading) → Encoded m 179 (fun x => Store.rack x.s) (rackOf md)
  | .literal => rackOut m _ (fun k l f => (sealedWrite .literal l f (stages m .literal k l f)).widen)
  | .guarded => Fit23.rackF m

def rack (p : Plan) :
    Encoded m 179 (fun x => Store.rack x.s) (fun x => (p.call x).effect.mail.rack) :=
  (rackBy m p.mode).change (by intro x _; dsimp only; rw [rackOf_call])

end
end Gacs.Paper.Uniform.Live.Access
