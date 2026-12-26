module

public import Gacs.Paper.Uniform.LiveSealTerm23
public import Gacs.Paper.Uniform.LivePace

@[expose] public section

/- One lane of Pace23.step as literal terms on the deployed sample. -/
namespace Gacs.Paper.Uniform.Live.Fit23
open Twelve Template Access Pace23
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

variable (m : ℕ) (k land : Bool)

abbrev G (x : Sample) := atLevel x.s
abbrev toward (back : Bool) := if back then !k else k
abbrev portAt (back : Bool) (x : Sample) := Pace23.port (G x) (pre x) k land back
abbrev peerAt (back : Bool) (f : Field) (x : Sample) : Letter :=
  (portAt k land back x).bind (fun l => ((pre x).side (toward k back)).mail k l f)

theorem port_eq (back : Bool) (x : Sample) : portAt k land back x =
    if ((land != back) && ((current x).head.addr == endAddr x.s (toward k back))) = true then none
    else path (leg (toward k back) x) back land := rfl

def blockF (back : Bool) : Flag m 68 (fun x =>
    (land != back) && ((current x).head.addr == endAddr x.s (toward k back))) :=
  Flag.both (Flag.bit (land != back)) (Access.last m (toward k back))

def hasF (back : Bool) : Flag m 90 (fun x => (portAt k land back x).isSome) :=
  (Flag.choose (Flag.yes ((blockF m k land back).widen (e := 88))) (Flag.bit false)
    ((pick m (toward k back) (fun e => (path e back land).isSome)).widen (e := 88))).change (by
      intro x _; dsimp only; rw [port_eq]; split <;> rfl)

def peerF (back : Bool) (f : Field) : Packet m 90 (peerAt k land back f) :=
  (Packet.choose (Flag.yes ((blockF m k land back).widen (e := 88))) Packet.absent
    (Access.transfer m (toward k back) k f (fun e => path e back land))).rename (by
      intro x; unfold peerAt; rw [port_eq]; split <;> rfl)

def phaseF {d : ℕ} {a : Sample → Letter} (p : Packet m (d+1) a) : Flag m (d+3) (fun x => phase (a x)) :=
  p.any (fun _ => Stamp.flag) p.tag.flag

def rest0F {a : Sample → Letter} (p : Packet m 90 a) : Flag m 96 (fun x => rest (a x) == 0) :=
  (Flag.choose (Flag.yes (p.seen.widen (e := 94)))
    (Test.flag (p.tag.target.eq (Form.const 0))) (Flag.bit true)).change (by
      intro x _
      apply congrArg Bool.toNat
      apply Bool.eq_iff_iff.mpr
      rcases p.exact x with h|h <;> simp [h,rest])

abbrev ownAge (x : Sample) : Letter := (current x).old.rack k land .age
def mineF (f : Field) : Packet m 90 (fun x => (current x).old.rack k land f) := (localTag m k land f).widen

/-- Absent ports pass. Present ports compare the two phase bits. -/
def calmF (back want : Bool) : Flag m 100 (fun x =>
    (portAt k land back x).all (fun l =>
      ((phase (((pre x).side (toward k back)).mail k l .age)) != phase (ownAge k land x)) == want)) :=
  let a : Flag m 92 (fun x => phase (peerAt k land back .age x)) := phaseF m (peerF m k land back .age)
  let b : Flag m 92 (fun x => phase (ownAge k land x)) := phaseF m (mineF m k land .age)
  let c : Flag m 97 (fun x => (phase (peerAt k land back .age x) != phase (ownAge k land x))) :=
    (Flag.neg (Test.flag (Flag.same a b))).change (by
      intro x _; dsimp only; cases phase (peerAt k land back .age x) <;> cases phase (ownAge k land x) <;> rfl)
  let d : Flag m 98 (fun x => (phase (peerAt k land back .age x) != phase (ownAge k land x)) == want) := by
    cases want
    · exact (Flag.neg c).change (by intro x _; simp)
    · exact c.widen.change (by intro x _; simp)
  (Flag.choose (Flag.yes ((hasF m k land back).widen (e := 98))) d (Flag.bit true)).change (by
    intro x _
    apply congrArg Bool.toNat
    dsimp only [peerAt]
    cases portAt k land back x <;> simp)

def readyF : Flag m 102 (fun x => Pace23.ready (G x) (pre x) k land) :=
  (Flag.both (Flag.both ((rest0F m (mineF m k land .age)).widen (e := 100)) (calmF m k land true true))
    ((calmF m k land false false).widen (e := 101))).change (by
      intro x _
      apply congrArg Bool.toNat
      unfold Pace23.ready
      refine congrArg₂ (· && ·) (congrArg₂ (· && ·) rfl ?_) ?_
      · refine congrArg (fun f => Option.all f (portAt k land true x)) (funext fun l => ?_)
        change _ = (phase (((pre x).side (toward k true)).mail k l .age) != phase (ownAge k land x))
        cases phase (((pre x).side (toward k true)).mail k l .age) <;> cases phase (ownAge k land x) <;> rfl
      · refine congrArg (fun f => Option.all f (portAt k land false x)) (funext fun l => ?_)
        change _ = (phase (((pre x).side (toward k false)).mail k l .age) == phase (ownAge k land x))
        cases phase (((pre x).side (toward k false)).mail k l .age) <;> cases phase (ownAge k land x) <;> rfl)

end
end Gacs.Paper.Uniform.Live.Fit23
