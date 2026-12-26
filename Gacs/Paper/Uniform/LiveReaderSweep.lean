module

public import Gacs.Paper.Uniform.LiveReaderDirectory

/-! §19.1. Compile the endpoint sum for one syndrome and the column-by-column return sweep. Both use the existing local routing gates. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Script
open Twelve Template Parity
open scoped Classical
noncomputable section
variable {m : ℕ} {D : Sample → Need}
variable {W N Z I G H Y A J : Sample → ℕ}

open Parity.Syntax (branch spanRow scanRow takeRow sweepRow sumRow length)
variable {F : Sample → MapAt}

def normalizeAt (n : Form m 40 N) (i : Form m 64 I) (k : ℕ) (z : Form m 158 Z)
    (f : Form m 165 (fun t => F t (I t))) :
    Wiring m 181 (fun t => normalize (N t) k (F t) (Z t) (I t)) :=
  let size := spanRow n
  let first := sweepRow (F:=fun t => pick (F t) true) n (Form.const k) true i z.widen
    (takeRow f i ((z.sub (Form.const 1)).div (Form.const 4)).widen true).widen
  let u := z.sub size.widen
  let last := sweepRow (F:=fun t => pick (F t) false) n (Form.const k) false i u
    (takeRow f i ((u.sub (Form.const 1)).div (Form.const 4)).widen false).widen
  Wiring.choose ((z.lt size.widen).widen (e:=179)) first last

open Recover.Tree

def broadcast (n : Form m 39 N) (w : Form m 39 W) (i : Form m 63 I)
    (z : Form m 150 Z) (a : Register) :
    Wiring m 184 (fun t => distribute (N t) (W t) a (Z t) (I t)) :=
  let size := n.mul w
  let group := sumRow w.widen n.widen ((z.sub (Form.const 1)).div (Form.const 4)).widen i.widen
  let pass := sweepRow (F:=fun t => Parity.collect (W t) (N t))
    size (Form.const pending.val) true i.widen z.widen group
  let u := z.sub (spanRow size).widen
  let v := u.sub (Parity.Syntax.length w.widen).widen
  let back := normalizeAt (F:=fun t j => j % W t) size i.widen pending.val v.widen (i.mod w.widen).widen
  let done := branch ((v.lt (scanRow size).widen).widen (e:=182)) back.widen
    (line a.val (Operation.fixed (.copy (none,result))))
  let both := branch ((u.lt (Parity.Syntax.length w.widen).widen).widen (e:=182))
    (line pending.val (Operation.fixed (.copy (none,result)))) done
  branch ((z.lt (spanRow size).widen).widen (e:=182)) pass.widen both

end
end Gacs.Paper.Uniform.Live.Recover.Script

