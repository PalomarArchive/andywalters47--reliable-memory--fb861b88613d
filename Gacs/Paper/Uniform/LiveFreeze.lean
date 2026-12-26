module

public import Gacs.Paper.Uniform.LiveReceived

/-! I → F. Reconstruct the two old age tests and their
shared stop. Silence is distinguished from an age of zero.
Even the guarded branch only proves the local rule. Fresh
arrivals and synchronized decoding still need histories. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Access
open Twelve Template
open scoped Classical
noncomputable section

def oldLatch (x : Sample) := (current x).old.latch
def held (md : Reading) (j : Bool) (x : Sample) :=
  candidate x.s md (current x).head.age ((oldLatch x).port j)
def halted (md : Reading) (x : Sample) := stop x.s md (current x).head.age (oldLatch x)
def closed (x : Sample) := !(oldLatch x).receiving || decide (x.s.compute ≤ (current x).head.age)

variable (m : ℕ)

def splitLatch :=
  let t := (oldPanel m).latch.map
    (B := fun x => Digits.flag.both (Store.heard x.s).pair)
    (b := fun x => ((oldLatch x).receiving,(oldLatch x).port))
    (fun _ u => (u.receiving,u.port)) (fun _ _ => rfl) (fun _ => rfl)
  Inlet.separate (fun _ => Digits.flag) (fun x => (Store.heard x.s).pair)
    (fun x => (oldLatch x).receiving) (fun x => (oldLatch x).port)
    ((Sizes.bit m).widen (e := 41)) t

def receiving : Flag m 47 (fun x => (oldLatch x).receiving) := (splitLatch m).1.bit

def previous (j : Bool) : Snapshot m 52 (fun x => (oldLatch x).port j) :=
  Snapshot.read (Inlet.pair (Sizes.heard m).widen (splitLatch m).2 j)

def freeze (md : Reading) (j : Bool) : Snapshot m 68 (held md j) :=
  let a := previous m j
  let q := (waitFor m).div (Form.const 4)
  let t := (a.atAge.add q.widen).widen (e := 62)
  let b := Flag.both (Flag.bit (md == Reading.guarded)) (Test.flag (t.le (age m)))
  Snapshot.choose (Flag.yes b) Snapshot.blank a.widen

def allowed (md : Reading) (j : Bool) :
    Flag m 75 (fun x => safe x.s (held md j x).age) :=
  let v := (freeze m md j).age
  let a := (waitFor m).widen (e := 68)
  let b := (Form.use (f := fun x => x.s.process) Template.process).widen (e := 69)
  let d := Test.both ((a.lt v.number).widen (e := 72)) ((v.number.add a).le b)
  (Flag.either (Flag.neg v.seen).widen (Test.flag d)).change (by
    intro x _
    dsimp only
    rcases v.exact x with h|h <;> rw [h] <;> rfl)

def halt (md : Reading) : Flag m 77 (halted md) :=
  let a := Flag.either (Flag.bit (md == Reading.literal))
    (Test.flag (((waitFor m).widen (e := 62)).le (age m)))
  Flag.both (Flag.both a.widen (allowed m md false)) (allowed m md true).widen

def noListen : Flag m 67 closed :=
  let c := (Form.use (f := fun x => x.s.compute) Template.compute).widen (e := 62)
  Flag.either (Flag.neg (receiving m)).widen (Test.flag (c.le (age m)))

def maskedOut {v : Sample → Heard} (u : Snapshot m 68 v) :
    Flag m 75 (fun x => mask x.s (v x)) :=
  let a := Test.flag (u.age.number.lt (waitFor m).widen)
  let b := Flag.both u.age.seen.widen a
  (Flag.either u.doomed.widen (Flag.both u.newborn.widen b)).change (by
    intro x _
    unfold mask
    dsimp only
    rcases u.age.exact x with h|h <;> rw [h] <;> rfl)

end
end Gacs.Paper.Uniform.Live.Access
