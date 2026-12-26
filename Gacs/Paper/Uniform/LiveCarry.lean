module

public import Gacs.Paper.Uniform.LiveResend

/-! I → F. Write both courier registers. On a paid leg
Cur and Prev use the two stamps in the selected orientation.
A repeated call in the same age has no effect on the pair. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Template
open scoped Classical
noncomputable section

namespace Trip
variable {m : ℕ} {c : Sample → Copy} (r : Trip m 144 c)

def carryingEdit (x : Sample) (z : Copy) :=
  let i := Access.localPort z.travel x
  let a := Boot.ordinal x
  let y := i.center.mail
  let d := readNeighbor x.s i z.travel
  let u := readNeighbor x.s i (!z.travel)
  (z.post a y d).getD (z.move a y u d)

def changeAt : Action m 180 (fun x => carryingEdit x (c x)) :=
  r.dispatch (Access.outgoing r) (Access.other r false) (Access.other r true)

end Trip

namespace Flight
variable {m : ℕ} {v : Sample → Option Leg} (g : Flight m 144 v)

theorem latch (a b c : Bool) (msg : Letter) (d e f g : Orders) :
    (if a then none else if b then none else if c then none else msg) =
      (if a then (none,d) else if b then (none,e) else if c then (none,f) else (msg,g)).1 := by
  cases a <;> cases b <;> cases c <;> rfl

def scalar (j : Bool) (o : Sample → Orders) : Packet m 192 (fun x =>
    (carrying x.s (looks (Access.input x)) (v x) (o x) (Access.adv x)).1 j) := by
  let r := g.path
  let a := r.changeAt.finish (Access.outgoing r).widen
  let b := Packet.choose (Flag.yes (r.src.start.same r.dst.start)).widen Packet.absent a
  let t := Packet.choose (Flag.yes (g.tick.same (Form.const 0))).widen Packet.absent b
  let clear := Packet.choose (Flag.yes (Access.denied m)).widen Packet.absent t
  let dir := Packet.choose (Flag.yes (Flag.beq (Flag.bit j) r.direction)).widen clear
    (Access.outgoing r).widen
  let power := Flag.both g.active.widen (Access.advanced m)
  exact (Packet.choose (Flag.yes power).widen dir (Access.mailOf m j .center).widen).rename (by
    intro x
    rcases g.exact x with h|h <;> rw [h]
    · cases Access.adv x
      · simp only [carrying,Bool.and_false,Bool.false_eq_true,↓reduceIte];rfl
      simp only [carrying,Option.isSome_some,↓reduceIte,Bool.and_true,Leg.step]
      split
      · exact latch _ _ _ _ _ _ _ _
      rfl
    rfl)

end Flight

namespace Access

def job (p : Plan) (x : Sample) :=
  (visit p x).issue (utility x.s.next) (current x).head (current x).old.votes.order

def selected (p : Plan) (x : Sample) := (job p x).leg

def initialOps (md : Reading) (x : Sample) :=
  if md == .guarded then Deck23.stage x.s (looks (input x)) else
  let base := send x.s md (pre x) {}
  if (current x).head.member then getBoth x.s md (current x).head.age (oldLatch x)
    (fun j => arrived md j x) base else base

def assigned (p : Plan) (x : Sample) := (job p x).assign (initialOps p.mode x)

def courier {m : ℕ} (p : Plan) (g : Flight m 144 (selected p)) :
    Encoded m 199 (fun x => (Store.header x.s).optional.pair)
      (fun x => (p.call x).effect.mail.courier) :=
  let l := (g.scalar false (assigned p)).pack
  let r := (g.scalar true (assigned p)).pack
  Form.cons l (Sizes.letter m).widen r.widen

end Access
end
end Gacs.Paper.Uniform.Live
