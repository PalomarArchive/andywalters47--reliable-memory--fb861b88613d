module

public import Gacs.Paper.Uniform.LiveRadio
public import Gacs.Paper.Uniform.LiveDeckTerm23

/-! I → F. The old receive interval, guarded blanking
or literal overwrite, and both peer data references of
§19.4 precede the independent work on local drawers. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Access
open Template
open scoped Classical
noncomputable section

variable (m : ℕ) (md : Reading)

def mails : Wiring m 138 (fun x => send x.s md (pre x) {}) := by
  let a := (edit m md false .util false).transport false false .util Wiring.clear
  let b := ((edit m md false .pay false).widen (n := 122)).transport false false .pay a
  let c := ((edit m md false .util true).widen (n := 124)).transport false true .util b
  let d := ((edit m md false .pay true).widen (n := 126)).transport false true .pay c
  let e := ((edit m md true .util false).widen (n := 128)).transport true false .util d
  let f := ((edit m md true .pay false).widen (n := 130)).transport true false .pay e
  let g := ((edit m md true .util true).widen (n := 132)).transport true true .util f
  exact ((edit m md true .pay true).widen (n := 134)).transport true true .pay g

variable {m d : ℕ} {v : Sample → Orders} (j : Bool)

def receive (f : Field) (dst : ℕ) (o : Wiring m (d+100) v) :
    Wiring m (d+102) (fun x => Live.transfer (v x) dst ((packet md j f x).map Prod.snd)) :=
  let k := !j
  let w := Wiring.transfer dst (!k) ((picked m k true f (md == .literal)).widen (by omega)) o
  let t := got m md j f
  (Wiring.choose ((Flag.yes t.seen).widen (by omega)) w o).rename (by
    intro x
    rcases (inFrom m (!j) true f (md == .literal)).exact x with z|z
    · simp only [packet,addressed,z,Option.bind_some,Option.bind_eq_bind]
      split <;> rfl
    simp only [packet,addressed,z,Option.bind_none,Option.bind_eq_bind]
    rfl)

def getLanes (o : Wiring m (d+100) v) :
    Wiring m (d+110) (fun x => getSide x.s md (current x).head.age (oldLatch x)
      (fun i => arrived md i x) (v x) j) := by
  let a := freeze m md j
  let missing : Flag m 69 (fun x => (held md j x).age.isNone) :=
    (Flag.neg a.age.seen).change (by intro x _; dsimp only; cases (held md j x).age <;> rfl)
  let mask := Flag.either missing.widen (maskedOut m a)
  let wipe := Wiring.choose ((Flag.yes mask).widen (by omega))
    ((o.fill (Slot.retrieved j) false).fill (Slot.received j) false) o
  let pay := receive md j .pay (Slot.received j) o
  let data := receive md j .util (Slot.retrieved j) pay
  let old := maskedOut m ((previous m (!j)).widen)
  let hidden := Flag.both (Flag.bit (md == Reading.literal)) old
  let post := Wiring.choose ((Flag.yes hidden).widen (by omega))
    ((pay.fill (Slot.retrieved j) false).widen (by omega)) data
  let guarded := Flag.both (Flag.bit (md == Reading.guarded)) (halt m md)
  let q := Wiring.choose ((Flag.yes guarded).widen (by omega)) (wipe.widen (by omega)) post
  exact Wiring.choose ((Flag.yes (noListen m)).widen (by omega)) (o.widen (by omega)) q

def literalOps (x : Sample) :=
  let base := send x.s .literal (pre x) {}
  if (current x).head.member then getBoth x.s .literal (current x).head.age (oldLatch x)
    (fun j => arrived .literal j x) base else base

def initialLiteral (m : ℕ) : Wiring m 160 literalOps :=
  let o := mails m .literal
  let r := getLanes .literal true (getLanes .literal false o)
  Wiring.choose (Flag.yes (member m)).widen r o.widen

def initial (m : ℕ) : Wiring m 160 (initialOps md) :=
  match md with
  | .guarded => (Fit23.wholeStage (m := m)).widen
  | .literal => (initialLiteral m).rename (fun _ => rfl)

end
end Gacs.Paper.Uniform.Live.Access
