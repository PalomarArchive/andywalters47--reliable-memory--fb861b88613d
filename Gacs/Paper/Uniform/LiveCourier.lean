module

public import Gacs.Paper.Uniform.LiveSpread

/-! I → F. The immediate upstream and downstream old internal
mailboxes, in the selected direction. A same-colony edge is
needed even when an external port is perfectly visible. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Access
open Twelve Template
open scoped Classical
noncomputable section

variable (m : ℕ) (k j : Bool)

def localPort (k : Bool) (x : Sample) := wavePorts (looks (input x)) k

def mailOf (q : Nine.Direction) :
    Packet m 58 (fun x => (memory q x).courier k) :=
  Packet.unpack (Inlet.pair (Sizes.letter m).widen (RegisterIn.atPort m q).courier k)

def courierOf : Packet m 67 (fun x => (side j x).old.courier k) :=
  (Packet.choose (p := on j) (shown m j)
    (mailOf m k (direction j)).widen Packet.absent).rename (by
      intro x; rw [screened]; split <;> rfl)

def sideAge : Form m 62 (fun x => (side j x).head.age) :=
  Form.use ((headIn (some j)).age.rename (by
    intro x
    change _ = ((Control.masked (ports (input x.blur) Cell.raw)).side j).2.core.val.age.val
    rw [old]
    change _ = (x.blur.seen.side j).2.core.val.age.val
    rw [seen];rfl))

def currentAge : Flag m 66 (fun x => (side j x).head.age == (current x).head.age) :=
  (sideAge m j).same (age m)

def chosenMail : Packet m 69 (fun x => ((localPort k x).side j).mail) :=
  (Packet.choose (Flag.yes (currentAge m j)).widen
    (courierOf m k j) (courierOf m (!k) j)).rename (by
      intro x
      change (if (side j x).head.age == (current x).head.age then _ else _) =
        (side j x).old.courier (if (side j x).head.age == (current x).head.age then k else !k)
      split <;> rfl)

def neighborMail : Packet m 86 (fun x => readNeighbor x.s (localPort k x) j) :=
  Packet.choose (Flag.yes (pick m j (fun h => h == .same)))
    (chosenMail m k j).widen Packet.absent

variable {m : ℕ} {c : Sample → Copy}

def outgoing (r : Trip m 144 c) :
    Packet m 149 (fun x => (current x).old.courier (c x).travel) :=
  (Packet.choose (Flag.yes r.direction)
    (mailOf m true .center).widen (mailOf m false .center).widen).rename
    (by intro x; cases (c x).travel <;> rfl)

def other (r : Trip m 144 c) (ahead : Bool) : Packet m 149 (fun x =>
    readNeighbor x.s (localPort (c x).travel x)
      (if ahead then (c x).travel else !(c x).travel)) :=
  (Packet.choose (Flag.yes r.direction)
    (neighborMail m true ahead).widen (neighborMail m false (!ahead)).widen).rename
    (by intro x; cases (c x).travel <;> cases ahead <;> rfl)

def usePrevious (r : Trip m 144 c) : Flag m 149 (fun x =>
    ((localPort (c x).travel x).side (!(c x).travel)).who.age !=
     (localPort (c x).travel x).center.who.age) :=
  (Flag.choose (Flag.yes r.direction).widen
    (Flag.neg (currentAge m false)).widen (Flag.neg (currentAge m true)).widen).change
    (by intro x _; dsimp only; cases (c x).travel <;> rfl)

def denied (m : ℕ) : Flag m 72 (fun x =>
    !((current x).head.member || (current x).head.germ) ||
    decide ((current x).head.addr < 0 ∨ x.s.Q ≤ (current x).head.addr)) := by
  let a : Flag m 66 (fun x => (current x).head.germ) :=
    Form.use (Bit.ofGate (atKind none .germ))
  let b := Test.flip (nonnegative m)
  let y := Test.either b (((Names.address m).widen (e := 63)).le (ordinal m) |>.widen)
  exact (Flag.either (Flag.neg (Flag.either (member m) a)).widen (Test.flag y).widen).change
    (by
      intro x _
      dsimp only
      rw [addr]
      apply congrArg Bool.toNat
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      omega)

end
end Gacs.Paper.Uniform.Live.Access
