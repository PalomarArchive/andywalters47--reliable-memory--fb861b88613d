module

public import Gacs.Paper.Uniform.LiveParityOld

/-! §19.3. The return arithmetic addresses the mirrored
opposite-half redundancy. No physical bit is permuted across
the base-bit lanes. The guard excludes the other half. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}

open Template
open scoped Classical
namespace Syntax
variable {m : ℕ} 

variable {D : Sample → Need} (u : Demand m 144 D)

def stride : Form m 14 (fun t => Layout.pitch (D t).level.P) :=
  (Form.const 54).mul ((groupWidth u).sub (Form.const 1))

def distance : Form m 145 (fun t => (D t).addr.toNat - (D t).input.start) :=
  (coord u).widen.sub u.input.start

def offset : Form m 152 (fun t => Layout.offset (D t).input.start (Height.half (D t).level)
    (isRight (D t)) (D t).addr.toNat) :=
  let h := (Form.const 2).mul (halfSize u)
  nearEnd u ((distance u).mod h.widen).widen (Flag.neg (rightSide u))

def label : Form m 153 (fun t => Layout.label (D t).level.P
    (D t).input.start (Height.half (D t).level)
    (isRight (D t)) (D t).addr.toNat) :=
  (offset u).div (stride u).widen

def bit : Form m 155 (fun t => Layout.bit (D t).level.P
    (D t).input.start (Height.half (D t).level)
    (isRight (D t)) (D t).addr.toNat) :=
  let w := (Form.const 2).mul ((offset u).mod (stride u).widen)
  let q := (distance u).div ((Form.const 2).mul (halfSize u)).widen
  w.add q.widen

def cross : Form m 156 (fun t => Layout.transport (D t).level.P (54*(D t).level.P)
    (D t).input.start (Height.half (D t).level) (isRight (D t)) (D t).addr.toNat) :=
  (((label u).div (Form.const 8)).mul (fieldWidth u).widen).add (bit u)

def which : Form m 164 (fun t => Layout.target (D t).level.P (54*(D t).level.P)
    (D t).input.start (Height.half (D t).level) (isRight (D t)) (D t).addr.toNat) :=
  let keep := (bit u).lt (fieldWidth u).widen
  let inside := (label u).lt ((Form.const 8).mul (groupWidth u)).widen
  let end_ := (offset u).lt (halfSize u).widen
  let right := (coord u).widen.lt (u.input.start.add ((Form.const 4).mul (halfSize u)).widen)
  let left := u.input.start.le (coord u).widen
  let c := Test.both left.widen
    (Test.both right.widen (Test.both end_.widen (Test.both inside.widen keep)))
  Form.choose c ((label u).mod (Form.const 8)).widen (Form.const 8)

def broadFrame (u : Need) :=
  (Height.staging u.level u.input.start u.input.slot u.output.slot).table (isRight u)

def payloadTerms :
    Frames m (fun t => broadFrame (D t)) (fun t => (D t).addr.toNat) where
  size := cells u
  width := (fieldWidth u).widen
  lanes := (groupWidth u).widen
  count := (payloadCount u).widen
  fromSlot := ((Form.const 2).mul u.input.slot).widen
  toSlot := redun u
  site := coord u
  data := (oldAt u).widen
  back := (cross u).widen
  which := (which u).widen
  phase := (index (payloadCount u).widen (groupNo u) (stripeNo u)).widen

end Syntax


end
end Gacs.Paper.Uniform.Live.Parity

