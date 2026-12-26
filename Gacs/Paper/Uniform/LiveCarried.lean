module

public import Gacs.Paper.Uniform.LivePickup

/-! I → F. The same paid leg determines scalar and wide
mail. The final vote and surviving Finish retain their
position after the local copies and data routing. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Template
open scoped Classical
noncomputable section

namespace Flight
variable {m : ℕ} {v : Sample → Option Leg} (g : Flight m 144 v)
  {u : Sample → Orders}

theorem effect (a b c : Bool) (msg : Letter) (d e f g : Orders) :
    (if a || b then (if a then d else e) else if c then f else g) =
      (if a then (none,d) else if b then (none,e) else if c then (none,f) else (msg,g)).2 := by
  cases a <;> cases b <;> cases c <;> rfl

def wide (o : Wiring m 180 u) : Wiring m 202 (fun x =>
    (carrying x.s (looks (Access.input x)) (v x) (u x) (Access.adv x)).2) := by
  let r := g.path
  let write := r.writing r.changeAt o
  let take := r.picking (Access.outgoing r) write
  let direct := Wiring.choose (Flag.yes (r.src.start.same r.dst.start)).widen
    (r.directMove o).widen take
  let wipe := o.write r.inner.widen (Operation.fixed (.fill false))
  let off := Access.denied m
  let start := Wiring.choose (Flag.yes off).widen o.widen wipe
  let clear := Flag.either off.widen (g.tick.same (Form.const 0))
  let route := Wiring.choose (Flag.yes clear).widen start.widen direct
  let save := route.write (r.inner.add (Form.const 1)).widen (Operation.copy (Link.home r.inner.widen))
  let power := Flag.both g.active.widen (Access.advanced m)
  exact (Wiring.choose (Flag.yes power).widen save o.widen).rename (by
    intro x
    rcases g.exact x with h|h <;> rw [h]
    · cases Access.adv x
      · rfl
      simp only [carrying,Option.isSome_some,↓reduceIte,Bool.and_true,Leg.step]
      exact congrArg (g.route x).remember (effect _ _ _ _ _ _ _ _)
    rfl)

end Flight

namespace Access

def carry (p : Plan) (x : Sample) :=
  (carrying x.s (looks (input x)) (selected p x) (assigned p x) (adv x)).2

def endingOps (p : Plan) (x : Sample) :=
  let a := current x
  let o := if a.head.member then hold x.s a.head.age (carry p x) else carry p x
  if cut x && a.head.member then finish o else o

def endWiring {m : ℕ} (p : Plan) (g : Flight m 144 (selected p))
    (o : Wiring m 180 (assigned p)) :
    Wiring m 208 (endingOps p) :=
  let start := g.wide o
  let vote := start.vote Slot.hold (Slot.vote 0) (Slot.vote 1) (Slot.vote 2)
  let hold := Wiring.choose (Flag.yes (closing m)).widen vote start
  let a := Wiring.choose (Flag.yes (member m)).widen hold start.widen
  let k := Flag.both (crossed m) (member m).widen
  Wiring.choose (Flag.yes k).widen a.closing a

end Access
end
end Gacs.Paper.Uniform.Live
