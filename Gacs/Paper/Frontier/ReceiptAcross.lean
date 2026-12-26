module

public import Gacs.Paper.Frontier.ReceiptEdge
public import Gacs.Paper.Frontier.ReceiptRackSize

/-! §18.1. A newly arriving stamp in a real landing slot came from the opposite outgoing slot in the observed history. The conclusion includes the direction-dependent adjacency edit and allows arbitrary previous labels. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
  {δ : ℝ} (j : Stage a.design δ) {x y : ℤ} {w u v t lo hi : Time} {k l : Bool} {f : Live.Field}

structure Seam (x y : ℤ) (lo hi : Time) (k : Bool) : Prop where
  left : Column a j x lo hi (Live.endAddr j.s k)
  right : Column a j y lo hi (Live.endAddr j.s (!k))
  link : Gap15.near j.A x k = y
  /-- Mail counts as touching only between colonies of one color. -/
  hue : ∀ u ∈ Set.Icc lo hi, (j.data x u).core.val.color = (j.data y u).core.val.color

variable {z : Live.Stamp} (r : Seam a j x y lo hi k)
include r

theorem opposite : Gap15.near j.A y (!k) = x := by
  rw [←r.link]
  cases k <;> simp [Gap15.near,Ten.shift]

theorem seamAhead (call : PhysicalRead j.A x u t) (start : lo ≤ u) (stop : t ≤ hi) :
    (sight a j x u).adjacent k = true :=
  touches a j r.left r.right r.link start stop call (r.hue u ⟨start,call.before.le.trans stop⟩)

theorem seamBehind (call : PhysicalRead j.A y u t) (start : lo ≤ u) (stop : t ≤ hi) :
    (sight a j y u).adjacent (!k) = true :=
  touches a j r.right r.left (opposite a j r) start stop call (r.hue u ⟨start,call.before.le.trans stop⟩).symm

theorem atBank (f : Live.Field) (call : PhysicalRead j.A y u t) (start : lo ≤ u) (stop : t ≤ hi) :
    (incoming j.s (sight a j y u) k true f).letter =
      (box a j (j.h x u) k false f).map (stamped .touching) :=
  checkBack f (sights a j r.right r.left (opposite a j r) start stop call) (seamBehind a j r call start stop)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
