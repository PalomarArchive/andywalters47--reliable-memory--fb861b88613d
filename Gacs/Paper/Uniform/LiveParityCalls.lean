module

public import Gacs.Paper.Uniform.LiveParitySelect

/-! §§9.9,19.1. A literal job sequence for a coefficient
and normalized contribution. The product-call selector,
temporary registers and elapsed time are all ordinary terms. -/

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

variable {W I Z N J Q : Sample → ℕ} {A : Sample → Inputs}

def pc (w : Form m 40 W) : Form m 44 (fun t => productCost (W t)) :=
  let t := ((Form.const 2).mul w).add (Form.const 3)
  (Form.const 1).add (((w.mul w).widen (e:=42)).mul t)

def fee (w : Form m 40 W) : Form m 45 (fun t => cost (W t)) :=
  (pc w).add (Form.const 3)

def length (w : Form m 40 W) : Form m 46 (fun t => charge (W t)) :=
  let u := (((Form.const 18).add ((Form.const 2).mul w)).add (Form.const 1)).add (Form.const 1)
  u.widen.mul (fee w)

def invokeRows (w : Form m 40 W) (a : Gates m 178 A I)
    (z : Form m 156 Z) (i : Form m 158 I) :
    Wiring m 192 (fun t => invoke (W t) (A t) (Z t) (I t)) :=
  let q := (pc w).add (Form.const 2)
  let endCall := Wiring.write (d:=177) Wiring.clear a.dest
    (Operation.fixed (.copy (none,acc)))
  let g := branch ((z.lt q.widen).widen (e:=190))
    (issueProduct w.widen (z.sub (Form.const 2)).widen i.widen) endCall.widen
  let f := branch ((z.eq (Form.const 1)).widen (e:=190)) (line right a.last).widen g
  branch ((z.eq (Form.const 0)).widen (e:=190)) (line left a.first).widen f

def weightRows (w : Form m 40 W) (n : Form m 155 N) (j : Form m 155 J)
    (q : Form m 155 Q) (src : ℕ) (z : Form m 154 Z) (i : Form m 158 I) :
    Wiring m 192 (fun t => jobs (W t)
      (weightOps (W t) (N t) (J t) (Q t) src) (Z t) (I t)) :=
  let args := weightedOps w.widen n j q src (z.div (fee w).widen) i
  invokeRows w args (z.mod (fee w).widen).widen i

end Syntax


end
end Gacs.Paper.Uniform.Live.Parity

