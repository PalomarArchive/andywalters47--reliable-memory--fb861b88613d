module

public import Gacs.Paper.Uniform.LiveSignTerm23

@[expose] public section

/- The rack with signal E inside rackOut's unchanged allowance, and the tap
filter read from the receiver's own old landing bit. -/
namespace Gacs.Paper.Uniform.Live.Fit23
open Twelve Template Access Pace23
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

variable (m : ℕ)

def signB (x : Sample) (k l : Bool) : Bool := Sign23.bit x.s (pre x) (same x) k l

def hereLane (d l : Bool) : Flag m 70 (fun x => Sign23.lane x.s l (aB d x)) := laneG m l (coordS d hereA)

def hereLive : Flag m 70 (fun x => (current x).head.live) :=
  (gateF m (p := fun x => x.seen.center.2.kind.live) ((livingAt none).rewrite (by intro x; rw [seen x]; rfl))
    (b := fun x => (current x).head.live) (by intro x; exact (decide_eq_true_iff).symm)).widen

def signF (k l : Bool) : Flag m 163 (fun x => signB x k l) :=
  let a := Flag.both ((hereLane m k l).widen (e := 160)) ((causeF m k l).widen (e := 160))
  let b := Flag.both ((hereLive m).widen (e := 161)) a
  (Flag.both ((sameF m).widen (e := 162)) b).change (by intro x _; rfl)

/-- What one switch stores: Pace mail with the age marker's spare bit set by E. -/
def signedRack (x : Sample) : Rack := fun k l f =>
  Sign23.stampIt (signB x k l) f (Pace23.sent x.s (pre x) k l f)

def markPacket {a : Sample → Letter} {b : Sample → Bool} (p : Packet m 163 a) (q : Flag m 163 b) :
    Packet m 163 (fun x => (a x).map (fun z => {z with adj := b x})) where
  data x := {p.data x with adj := b x}
  tag := ⟨p.tag.origin,p.tag.target,p.tag.posted,p.tag.flag,q⟩
  seen := p.seen.change (by intro x _; simp)
  exact x := by rcases p.exact x with h|h <;> simp [h]

def signedPacket (k l : Bool) (f : Field) : Packet m 170 (fun x => signedRack x k l f) := by
  let p : Packet m 163 (fun x => Pace23.sent x.s (pre x) k l f) := (sealedWrite .guarded l f
    (((editF m k l f).finish ((mineF m k l f).widen (e := 118))).widen (e := 122))).widen
  cases f
  · exact (markPacket m p (signF m k l)).widen
  all_goals exact p.widen

def rackF : Encoded m 179 (fun x => Store.rack x.s) signedRack := rackOut m _ (signedPacket m)

end
end Gacs.Paper.Uniform.Live.Fit23
