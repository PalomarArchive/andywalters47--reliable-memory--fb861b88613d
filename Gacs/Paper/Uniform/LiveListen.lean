module

public import Gacs.Paper.Uniform.LiveReceive23
public import Gacs.Paper.Uniform.LiveFreeze

/-! I → F. Write both local snapshots and the Receiving
register in one expression. All offers read the old triple,
including in the literal parallel stop-and-overwrite case. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Twelve Template
open scoped Classical
noncomputable section

namespace Access

variable (m : ℕ) (md : Reading)

def accept (j : Bool) : Snapshot m 112 (fun x =>
    ((oldLatch x).port j).accept (current x).head.age (arrived md j x)) :=
  let a := previous m j
  let t := receivedAge m md j
  let f := Flag.both t.seen.widen (Flag.neg (t.same a.age.widen))
  ⟨Live.Date.choose (Flag.yes f) t.widen a.age.widen,
    (Flag.choose (Flag.yes (t.seen.widen (e := 101))) (receivedAdj m md j) a.adj.widen).widen,
    (doom m md j a.doomed.widen).widen,
    (newborn m md j a.newborn.widen).widen,
    Form.choose (Flag.yes f) (age m).widen a.atAge.widen⟩

def unchanged (d : ℕ) (h : 52 ≤ d := by decide) : Reception m d oldLatch :=
  ⟨(receiving m).widen (by omega), fun j => (previous m j).widen h⟩

def listen : Reception m 116 (fun x => hear x.s md (current x).head.age
    (oldLatch x) (fun j => arrived md j x)) :=
  let hold : Reception m 112 (fun x => ⟨false, fun j => held md j x⟩) :=
    ⟨Flag.bit false,fun j => (freeze m md j).widen⟩
  let update : Reception m 112 (fun x => ⟨!(halted md x),fun j =>
      ((oldLatch x).port j).accept (current x).head.age (arrived md j x)⟩) :=
    ⟨(Flag.neg (halt m md)).widen,accept m md⟩
  let g := Flag.both (Flag.bit (md == Reading.guarded)) (halt m md)
  let u := Reception.choose (Flag.yes g).widen hold update
  Reception.choose (Flag.yes (noListen m)).widen (unchanged m 114) u

def armListen : Reception m 118 (fun x => armedHear x.s md (current x).head.age
    (oldLatch x) (fun j => arrived md j x)) :=
  let young := Test.flag ((age m).le (((Form.const 4).mul (Names.address m)).widen))
  let large := Test.flag ((Form.const (d:=61) 1024).le
    (Form.use (f := fun x => x.s.plan.K) Names.scale).widen)
  let currentTime := fun j => Test.flag (((previous m j).atAge.widen (e:=62)).le (age m))
  let dirty := Flag.neg (Flag.both (receiving m).widen (Flag.both (currentTime false) (currentTime true)))
  let before := Flag.both young.widen dirty
  let early := Flag.both (Flag.bit (md == Reading.guarded)) (Flag.both large.widen before)
  let blank : Reception m 116 (fun _ => {}) := ⟨Flag.bit true,fun _ => Snapshot.blank⟩
  Reception.choose (Flag.yes early).widen blank (listen m md)

def rawLatch (p : Plan) :
    Encoded m 188 (fun x => Store.latch x.s) (fun x => (Fit23.rawly p x).mail.latch) := by
  let defaultOff : Reception m 118
      (fun x => if p.mode == .guarded then {} else oldLatch x) := by
    cases h : p.mode
    · exact unchanged m 118
    · exact ⟨Flag.bit true,fun _ => Snapshot.blank⟩
  let next := Reception.choose (Flag.yes (member m)).widen (armListen m p.mode) defaultOff
  let blank : Reception m 178 (fun _ => {}) := ⟨Flag.bit true,fun _ => Snapshot.blank⟩
  let stage : Reception m 178 _ :=
    ⟨next.active.widen,fun j => (next.entry j).widen⟩
  let v := Reception.choose (Flag.yes (crossed m)).widen blank stage
  exact v.encode.change (by intro x _; rfl)

def writeLatch (p : Plan) :
    Encoded m 246 (fun x => Store.latch x.s) (fun x => (p.call x).effect.mail.latch) :=
  (Fit23.latchF p (Fit23.wholeTap m) ((rawLatch m p).widen)).change
    (by intro x _; dsimp only; rw [Fit23.after_call])

end Access
end
end Gacs.Paper.Uniform.Live

