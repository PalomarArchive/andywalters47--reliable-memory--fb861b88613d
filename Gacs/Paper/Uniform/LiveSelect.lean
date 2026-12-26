module

public import Gacs.Paper.Uniform.LiveCross

/-! I → F. Each peer input, activity flag and source bank
uses the same local edge. The destination stamp retains its
old flag except for Adj at a real seam. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Access
open Twelve Template
open scoped Classical
noncomputable section

def pre (x : Sample) := ports (looks (input x)) View.card
def route (land literal : Bool) (e : Edge) :=
  if literal then some land else path e true land

variable (m : ℕ)
def decorate {v : Sample → Stamp} (q : Tag m 88 v) (j : Bool) :
    Tag m 92 (fun x => stamped (leg j x) (v x)) := by
  let a := pick m j (fun e => e == .touching)
  let b := pick m j (fun e => e == .extended)
  exact {
    origin := Form.change q.origin.widen (by intro x _; cases leg j x <;> rfl)
    target := Form.change q.target.widen (by intro x _; cases leg j x <;> rfl)
    posted := Form.change q.posted.widen (by intro x _; cases leg j x <;> rfl)
    flag := Form.change q.flag.widen (by intro x _; dsimp only; cases leg j x <;> rfl)
    adj := Form.change (Flag.choose (Flag.yes a).widen (Flag.bit true)
      (Flag.choose (Flag.yes b).widen (Flag.bit false) q.adj))
        (by intro x _; dsimp only; cases leg j x <;> rfl) }

def transfer (j k : Bool) (f : Field) (r : Edge → Option Bool) :
    Packet m 88 (fun x => (r (leg j x)).bind (fun b => (side j x).old.rack k b f)) := by
  let haveIt := pick m j (fun e => (r e).isSome)
  let second := pick m j (fun e => (r e).getD false)
  let selected := Packet.choose (Flag.yes second) (sideChannel m j k true f).widen
    (sideChannel m j k false f).widen
  exact (Packet.choose (Flag.yes haveIt).widen selected Packet.absent).rename
    (by intro x; cases r (leg j x) with
        | none => rfl
        | some l => cases l <;> rfl)

def fromFront (k land : Bool) (f : Field) :
    Packet m 88 (fun x => forward x.s (pre x) k land f) :=
  transfer m k k f (fun e => path e false land)

def inFrom (k land : Bool) (f : Field) (literal : Bool := false) :
    Packet m 92 (fun x => (incoming x.s (pre x) k land f literal).letter) := by
  let a := transfer m (!k) k f (route land literal)
  let q := (Packet.widen a (e := 92)).map (fun x => stamped (leg (!k) x))
    (decorate m a.tag (!k))
  exact q.rename (by
    intro x
    change ((route land literal (leg (!k) x)).bind _).map _ =
      (match route land literal (leg (!k) x) with
      | none => Read.mk none 0
      | some l => Read.mk (((side (!k) x).old.rack k l f).map (stamped (leg (!k) x))) (track k l f)).letter
    cases route land literal (leg (!k) x) <;> rfl)

def picked (k land : Bool) (f : Field) (literal : Bool := false) :
    Form m 88 (fun x => (incoming x.s (pre x) k land f literal).bank) := by
  let j := !k
  let r := route land literal
  let haveIt := pick m j (fun e => (r e).isSome)
  let second := pick m j (fun e => (r e).getD false)
  let a := Form.choose (Flag.yes second) (Form.const (track k true f))
    (Form.const (track k false f))
  exact (Form.choose (Flag.yes haveIt).widen a (Form.const 0)).change (by
    intro x _
    change _ =
      (match r (leg j x) with
      | none => Read.mk none 0
      | some l => Read.mk (((side j x).old.rack k l f).map (stamped (leg j x))) (track k l f)).bank
    cases r (leg j x) with
    | none => rfl
    | some l => cases l <;> rfl)

end
end Gacs.Paper.Uniform.Live.Access
