module

public import Gacs.Paper.Uniform.LiveCut

/-! I → F. Literal extraction of the single random source,
including the reset and the old drawn bit. No other Cpt
repetition or command copy can re-sample a latched draw. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Access
open Twelve Template
open scoped Classical Template.Eval
noncomputable section

variable (m : ℕ)

def now (x : Sample) := clock x.s (current x).head.age
def visit (p : Plan) (x : Sample) : Visit :=
  ⟨x.s,(current x).head.addr,p.setup⟩

def age : Form m 62 (fun x => (current x).head.age) := Form.use Eval.clock
def tick : Form m 64 (fun x => (now x).tick) := Form.use Eval.localTime
def unit : Form m 3 (fun x => (now x).unit) := Form.use Eval.quarter
def round : Form m 64 (fun x => (now x).round) := Form.use Eval.which
def zero : Test m 67 (fun x => (current x).head.addr = 0) :=
  Form.use ((headIn none).addr.eq (Signed.lit 0))

def computing : Flag m 66 (fun x => (now x).computing) :=
  Form.use (Bit.ofGate Eval.enabled)
def third : Flag m 68 (fun x => (now x).round == 2) :=
  (Test.flag ((round m).eq (Form.const 2))).change (by intro x _; apply congrArg Bool.toNat; apply Bool.eq_iff_iff.mpr; simp)
def closing : Flag m 67 (fun x => (now x).closing) :=
  Form.use (Bit.ofGate Eval.closing)

def tail : Flag m 70 (fun x => (now x).tail) :=
  let a := Flag.both ((computing m).widen (e := 68)) (third m)
  let b := Form.lt ((Form.use (m := m) (f := fun x => 3*(now x).unit)
    Eval.thrice).add (Form.const 1) |>.widen) (tick m)
  Flag.both a (Test.flag b).widen

def capture (r : Fin 3) : Flag m 70 (fun x => (now x).capture r.val) :=
  let b := Form.use (m := m) (f := fun x => (decide (Eval.collect x r)).toNat)
    (Bit.ofGate (Eval.capture r))
  b.change (by
    intro x _
    change (decide (Eval.collect x r)).toNat =
      ((clock x.s (Eval.age x)).capture r.val).toNat
    apply congrArg Bool.toNat
    apply Bool.eq_iff_iff.mpr
    simp [Eval.collect,Clock.capture,Eval.block,Eval.active,Eval.tick,Eval.span,Eval.unit,
      clock,and_assoc])

def oldPanel := RegisterIn.atPort m .center

def eligible : Flag m 70 (fun x => !(current x).head.member || (current x).head.addr != 0) :=
  (Flag.either (Flag.neg (member m)).widen
    ((Flag.neg (Test.flag (zero m)))).widen).change (by intro x _; apply congrArg Bool.toNat; apply Bool.eq_iff_iff.mpr; simp)

def warm : Flag m 70 (fun x =>
    (now x).computing && (now x).round == 2 && decide ((now x).tick < (now x).unit)) :=
  Flag.both (Flag.both (computing m).widen (third m))
    (Test.flag ((tick m).lt (unit m).widen)).widen

def drawAt (p : Plan) :
    Flag m 68 (fun x => (now x).tick == 3*(now x).unit+1+(visit p x).code) :=
  let c := Form.mul (Form.const (m := m) (p.setup+42)) (Names.address m)
  let v := Form.add (Form.add ((Form.const 3).mul (unit m)) (Form.const 1)) c.widen
  (Test.flag ((tick m).eq v.widen)).change (by intro _ _; apply congrArg Bool.toNat; apply Bool.eq_iff_iff.mpr; simp [visit,Visit.code])

def pastTwo : Flag m 64 (fun x => decide ((current x).marchCount ≤ 130)) :=
  Form.use (Bit.ofGate (Num.le (localIn none).marchWait (Num.lit 130)))

def trigger (p : Plan) : Flag m 72 (fun x =>
    (now x).tail && (now x).tick == 3*(now x).unit+1+(visit p x).code &&
      (!(current x).old.drawn && decide ((current x).marchCount ≤ 130))) :=
  Flag.both (Flag.both (tail m) (drawAt m p).widen)
    (Flag.both (Flag.neg (Inlet.bit (oldPanel m).drawn)).widen (pastTwo m).widen)

def pulse (p : Plan) (x : Sample) := sample (visit p x) (current x)

theorem formula (j a b c x y z : Bool) :
    (if a then false else if b then false else if c then
      (if j then true else x) else if j then y else z).toNat =
      (if j then
        (if a then (false,false) else if b then (false,false) else
          if c then (true,x) else (y,z)).1
       else
        (if a then (false,false) else if b then (false,false) else
          if c then (true,x) else (y,z)).2).toNat := by
  cases j <;> cases a <;> cases b <;> cases c <;> rfl

def sampled (p : Plan) (j : Bool) :
    Flag m 78 (fun x => if j then (pulse p x).1 else (pulse p x).2) := by
  let q : Flag m 72 (fun x => if j then true else (current x).rand) := by
    cases j
    · exact (ran m).widen
    exact Flag.bit true
  let z : Flag m 72 (fun x => if j then (current x).old.drawn else (current x).old.retained) := by
    cases j
    · exact (Inlet.bit (oldPanel m).retained).widen
    exact (Inlet.bit (oldPanel m).drawn).widen
  let y := Flag.choose (Flag.yes (trigger m p)) q z
  let b := Flag.choose (Flag.yes ((warm m).widen (e := 74))) (Flag.bit false) y
  let a := Flag.choose (Flag.yes ((eligible m).widen (e := 76))) (Flag.bit false) b
  exact Form.change a (by
    intro x _
    exact formula j _ _ _ (current x).rand (current x).old.drawn (current x).old.retained)

def retained (p : Plan) :
    Flag m 158 (fun x => (p.call x).effect.mail.retained) :=
  (Flag.both (Flag.neg (crossed m)) (sampled m p false).widen).change (by
    intro x _; dsimp only; rw [reply]; rfl)

def drawn (p : Plan) :
    Flag m 158 (fun x => (p.call x).effect.mail.drawn) :=
  (Flag.both (Flag.neg (crossed m)) (sampled m p true).widen).change (by
    intro x _; dsimp only; rw [reply]; rfl)

def fresh : Flag m 46 (fun x => (current x).old.fresh) :=
  Inlet.bit (oldPanel m).fresh

def updated (p : Plan) : Flag m 158 (fun x => (p.call x).effect.mail.fresh) :=
  (Flag.choose (Flag.yes (crossed m)) (Flag.neg (member m)).widen (fresh m).widen).change
    (by intro x _; dsimp only; rw [reply]; rfl)

end
end Gacs.Paper.Uniform.Live.Access
