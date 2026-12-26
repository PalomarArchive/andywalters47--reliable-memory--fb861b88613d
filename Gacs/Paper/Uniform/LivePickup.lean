module

public import Gacs.Paper.Uniform.LiveGet

/-! I → F. The §18.5 wide action and its source address
use exactly the mutation computed for the scalar stamp.
Receipt reads the old local courier, even on a call which
also moves the peer courier. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Trip
open Template
open scoped Classical
noncomputable section
variable {m : ℕ} {c : Sample → Copy} (r : Trip m 144 c)
  {a : Sample → Mutation} {v : Sample → Orders}

def writing (u : Action m 180 a) (o : Wiring m 180 v) :
    Wiring m 188 (fun t => (c t).dispatch (a t)
      (((Access.localPort (c t).travel t).side (!(c t).travel)).who.age !=
        (Access.localPort (c t).travel t).center.who.age) (v t)) := by
  let z := r.inner.widen (e := 176)
  let tag := u.data.tag
  let pos := (tag.target.sub r.dst.start.widen).mod r.src.width.widen
  let stack := (o.widen (e := 182)).post pos z.widen
  let bank := o.write z (Operation.copy (Link.home r.src.box.widen))
  let post := Wiring.choose (Flag.yes r.src.stack).widen stack bank
  let prev := (r.inner.add (Access.usePrevious r).widen).widen (e := 180)
  let move := o.peer z (Link.remote (Flag.neg r.direction).widen prev)
  let clear := o.write z (Operation.fixed (.fill false))
  let other := Wiring.choose (Flag.yes u.moved).widen move clear
  let phrase := Wiring.choose (Flag.yes u.posted).widen post other
  exact (Wiring.choose (Flag.yes u.holds).widen o.widen phrase).rename (by
    intro t
    have e := u.data.exact t
    cases h : a t with
    | keep => rfl
    | clear => rfl
    | move _ _ => rfl
    | post b =>
      rw [h] at e
      simp only [Mutation.replace,Option.some.injEq,reduceCtorEq,or_false] at e
      rw [e]
      simp only [Copy.dispatch,Copy.write,Copy.sourceIndex,Mutation.posted,Mutation.holds,Bool.false_eq_true,↓reduceIte]
      cases (c t).src.place <;> rfl)

theorem delivery (p : Copy) (a : ℕ) (v : Letter) (z : Stamp) (o : Orders)
    (h : v = some z ∨ v = none) :
    (if !v.isSome || (!p.finish a || !(z.target == a)) then o else
      if p.dst.place.stacked then {o with get := some ((z.origin-p.src.start)%p.dst.place.w,p.inner)}
      else o.act p.dst.place.boxNo (.copy (none,p.inner))) = p.receive a v o := by
  rcases h with h|h <;> rw [h]
  · simp only [Copy.receive,Copy.targetIndex,Option.isSome_some,Bool.not_true,Bool.false_or]
    cases p.dst.place <;> rfl
  rfl

def picking {b : Sample → Letter} (mail : Packet m 149 b) (o : Wiring m 188 v) :
    Wiring m 194 (fun t => (c t).receive (Boot.ordinal t) (b t) (v t)) := by
  let pos := (mail.tag.origin.sub r.src.start.widen).mod r.dst.width.widen
  let stack := (o.widen (e := 190)).read pos.widen r.inner.widen
  let bank := o.write r.dst.box.widen (Operation.copy (Link.home r.inner.widen))
  let pick := Wiring.choose (Flag.yes r.dst.stack).widen stack bank
  let miss := Flag.either (Flag.neg r.ends).widen
    (Flag.neg (mail.tag.target.same (Access.ordinal m).widen))
  let no := Flag.either (Flag.neg mail.seen).widen miss
  exact (Wiring.choose (Flag.yes no).widen o.widen pick).rename
    (fun t => delivery (c t) (Boot.ordinal t) _ (mail.data t) _ (mail.exact t))

def directMove (o : Wiring m 180 v) :
    Wiring m 188 (fun t => (c t).aligned (Boot.ordinal t) (v t)) := by
  let both := o.write r.dst.box.widen (Operation.copy (Link.home r.src.box.widen))
  let stack := o.post (Form.const 0) r.dst.box.widen
  let bank := o.read (Form.const 0) r.src.box.widen
  let a := Wiring.choose (Flag.yes r.dst.stack).widen o.widen (stack.widen (e := 182))
  let b := Wiring.choose (Flag.yes r.dst.stack).widen bank.widen both
  let op := Wiring.choose (Flag.yes r.src.stack).widen a b
  exact (Wiring.choose (Flag.yes (Flag.neg r.ends)).widen o.widen op).rename (by
    intro t
    simp only [Copy.aligned]
    cases (c t).src.place <;> cases (c t).dst.place <;> rfl)

end
end Gacs.Paper.Uniform.Live.Trip
