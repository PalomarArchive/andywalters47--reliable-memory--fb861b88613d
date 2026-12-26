module

public import Gacs.Paper.Uniform.LiveReaderSeed

/-! §§9.9, 19.1. One instruction of the fixed syndrome and interpolation program, with the full product and reciprocal timing. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Script
open Twelve Template Parity
open scoped Classical
noncomputable section
variable {m : ℕ} {D : Sample → Need}
variable {W N Z I G H Y A J : Sample → ℕ}

open Recover.Tree
open Parity.Syntax (branch invokeRows)

def inside (w : Form m 40 W) (g : Form m 64 G) (i : Form m 64 I)
    (z : Form m 151 Z) (o : Recover.Tree.Op) :
    Wiring m 194 (fun t => o.body (W t) (G t) (Z t) (I t)) := by
  cases o with
  | load k a => exact line k (seed g i a).widen
  | join k flag =>
    cases flag
    · exact Wiring.choose ((z.lt (Form.const 1)).widen (e:=192))
        (line denominator (Operation.fixed (.xor (none,k+1) (none,k))))
        (line k (Operation.fixed (.copy (none,denominator))))
    exact (invokeRows w (product k) z.widen i.widen).widen
  | inv k =>
    let y := z.sub (Form.const 1)
    let r := Wiring.choose ((y.lt (invertTime w).widen).widen (e:=192))
      (inverseRows w y.widen i) (line k (Operation.fixed (.copy (none,inverse))))
    exact branch ((z.lt (Form.const 1)).widen (e:=192))
      (line denominator (Operation.fixed (.copy (none,k)))) r

def pulse (w : Form m 40 W) (g : Form m 64 G) (i : Form m 64 I)
    (z : Form m 151 Z) (o : Recover.Tree.Op) :
    Wiring m 196 (fun t => o.run (W t) (G t) (Z t) (I t)) :=
  Wiring.choose ((z.lt (clockRate w o).widen).widen) (inside w g i z o) Wiring.clear

end
end Gacs.Paper.Uniform.Live.Recover.Script

