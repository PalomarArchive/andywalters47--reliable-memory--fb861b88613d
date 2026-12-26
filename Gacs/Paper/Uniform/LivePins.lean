module

public import Gacs.Paper.Uniform.LiveScan
public import Gacs.Paper.Uniform.LivePinBase23

/-! I → F. Real old scalar pins in each of the three
physical cells. Adj comes from the old receiving latch,
Rand from the single retained sample at address zero, and
the local Cpt digit from the fixed old tape alphabet. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Access
open Nine Template
open scoped Classical Template.Eval
noncomputable section

variable (m : ℕ) (j : Spot)

def image (k : Direction) :
    Flag m 41 (fun x => decide ((read k x).tape 1 = binaryLetter true)) :=
  Form.use (Table.lookup (Eval.tape Uniform.device (Eval.Buffer Tips) k)
    (fun w => (decide (w 1 = binaryLetter true)).toNat))

def digit : Flag m 66 (fun x => (faceAt j x).bit) := by
  cases j with
  | none => exact (output m).widen
  | some k =>
    exact (Flag.both (looksAt m k) (image m (direction k)).widen).change (by intro t _; rfl)

theorem sense (t : Sample) :
    (faceAt j t.blur).color = printTone (atSite j t) ∧
      (faceAt j t.blur).head.addr = (atSite j t).core.val.addr.val := by
  cases j with
  | none => exact ⟨rfl,rfl⟩
  | some k =>
    have h : Control.masked t.blur.old = t.seen := seen t
    simp only [faceAt,atSide,looks,examine,face,old,h,atSite];exact ⟨rfl,trivial⟩

def color : Flag m 68 (fun x => (faceAt j x).color) :=
  let k := (headIn j).kind
  let arm := Gate.and (Num.lt (Num.lit 2) k) (Num.lt k (Num.lit 7))
  Form.use ((Bit.ite arm (cellIn j).dominant.widen (headIn j).color.widen).rename
    (by intro t; dsimp only; rw [(sense j t).1]; rfl))

def retainedHere : Flag m 68 (fun x =>
    (faceAt j x).old.retained && (faceAt j x).head.addr == 0) :=
  let x := atMemory m j Memory.retained
    (Inlet.bit (RegisterIn.atPort m (port j)).retained).widen
  let z : Test m 67 (fun t => (faceAt j t).head.addr = 0) :=
    Form.use (((headIn j).addr.eq (Signed.lit 0)).rewrite (by
      intro t; dsimp only; rw [(sense j t).2]))
  (Flag.both x (Test.flag z)).change
    (by intro t _; apply congrArg Bool.toNat; apply Bool.eq_iff_iff.mpr; simp)

end
end Gacs.Paper.Uniform.Live.Access
