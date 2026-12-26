module

public import Gacs.Paper.Uniform.LiveRecoverDispatch

/-! §§9.9, 19.1. Literal scalar operations for an arbitrary fixed stack register. Point and unit bits use the current column number, with no external field lookup. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Script
open Twelve Template Parity
open scoped Classical
noncomputable section
variable {m : ℕ} {D : Sample → Need}
variable {W N Z I G H Y A J : Sample → ℕ}

open Recover.Tree
open Parity.Syntax (fillBit Gates)

def seed (g : Form m 64 G) (i : Form m 64 I) (a : Seed) :
    Operation m 164 (fun t => a.read (G t) (I t)) := by
  cases a with
  | zero => exact Operation.fixed (.fill false)
  | box f => exact Operation.fixed (.copy (none,f.val))
  | unit => exact (fillBit (Parity.Syntax.unitBit i.widen)).widen
  | atPoint => exact (fillBit (Parity.Syntax.literalBit g.widen i.widen)).widen

def product (k : ℕ) : Gates m 178 (fun _ => productWith k) I :=
  ⟨Operation.fixed (.copy (none,k+1)),Operation.fixed (.copy (none,k)),Form.const k⟩

def inverseRows (w : Form m 40 W) (z : Form m 154 Z) (i : Form m 64 I) :
    Wiring m 192 (fun t => jobs (W t) reciprocalOps (Z t) (I t)) :=
  let a := z.div (Parity.Syntax.fee w).widen
  let b := z.mod (Parity.Syntax.fee w).widen
  Parity.Syntax.invokeRows w (Parity.Syntax.reciprocal a.widen i.widen).widen b.widen i.widen

def invertTime (w : Form m 40 W) : Form m 46 (fun t => reciprocalTime (W t)) :=
  ((Form.const 2).mul w).widen.mul (Parity.Syntax.fee w)

def clockRate (w : Form m 40 W) (o : Recover.Tree.Op) : Form m 48 (fun t => o.time (W t)) := by
  cases o with
  | load _ _ => exact Form.const 1
  | join _ flag =>
    cases flag
    · exact Form.const 2
    exact (Parity.Syntax.fee w).widen
  | inv _ => exact (Form.const 1).add ((invertTime w).add (Form.const 1))

end
end Gacs.Paper.Uniform.Live.Recover.Script

