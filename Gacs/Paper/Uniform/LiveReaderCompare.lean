module

public import Gacs.Paper.Uniform.LiveReaderLegal

/-! §§9.9, 19.5. Compare one received field against its exact upper limit. Each bit is routed once by the two-way normalization schedule and the residual comparison runs on its designated pins. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Script
open Twelve Template Parity
open scoped Classical
noncomputable section
variable {m : ℕ} {D : Sample → Need}
variable {W N Z I G H Y A J : Sample → ℕ}

open Parity.Syntax (branch fillBit scanRow)
variable {B S R : Sample → ℕ}

def cadence (h : Form m 40 H) : Form m 44 (fun t => Recover.Test.checkTime (H t)) :=
  (scanRow h).add (Form.const 5)

def timeTile (h : Form m 40 H) : Form m 46 (fun t => Recover.Test.duration (H t)) :=
  (Form.const 1).add ((h.add (Form.const 1)).widen.mul (cadence h))

def cycle (n : Form m 60 N) (b : Form m 60 B)
    (r : Form m 150 R) (k : ℕ) (z : Form m 151 Z) :
    Wiring m 178 (fun t => Recover.Test.cycle (N t) (B t) (R t) k (Z t)) :=
  let copy := line k (Operation.fixed (m:=m) (d:=177) (.copy (none,Recover.Test.save)))
  let test := line Recover.Test.save (Operation.fixed (m:=m) (d:=176)
    (.vote (none,Recover.Test.inverseSlot) (none,Recover.Test.ceiling) (none,k)))
  let check := Operation.choose ((r.lt n.widen).widen (e:=174))
    (Operation.fixed (.xor (none,result) (none,Recover.Test.save))) (Operation.fixed (.fill true))
  let a := branch ((z.eq (Form.const 3)).widen (e:=176)) test copy
  let c := branch ((z.eq (Form.const 2)).widen (e:=176)) (line Recover.Test.inverseSlot check).widen a
  let bit := fillBit (b.widen.bitAt r)
  let d := branch ((z.eq (Form.const 1)).widen (e:=176)) (line Recover.Test.ceiling bit).widen c
  branch ((z.eq (Form.const 0)).widen (e:=176))
    (line Recover.Test.save (Operation.fixed (.fill true))) d

def bitCompare (h : Form m 40 H) (s : Form m 60 S) (n : Form m 60 N) (b : Form m 60 B)
    (r : Form m 150 R) (k : ℕ) (z : Form m 150 Z) (i : Form m 64 I) :
    Wiring m 183 (fun t => Recover.Test.pulse (H t) (S t) (N t) (B t) k (R t) (Z t) (I t)) :=
  let a := normalizeAt (F:=fun t _ => S t+R t)
    h i Recover.Test.rawSlot z.widen (s.widen.add r).widen
  let v := cycle n b r k (z.sub (scanRow h).widen)
  Wiring.choose ((z.lt (scanRow h).widen).widen (e:=181)) a v.widen

def compareField (h : Form m 40 H) (s : Form m 60 S) (n : Form m 60 N) (b : Form m 60 B)
    (k : ℕ) (z : Form m 148 Z) (i : Form m 64 I) :
    Wiring m 196 (fun t => Recover.Test.check (H t) (S t) (N t) (B t) k (Z t) (I t)) :=
  let u := z.sub (Form.const 1)
  let f := bitCompare h s n b (u.div (cadence h).widen) k (u.mod (cadence h).widen) i
  (Wiring.choose ((z.eq (Form.const 0)).widen (e:=194))
    (line k (Operation.fixed (.fill false))) f.widen).rename (by
      intro t
      rw [Recover.Test.check]
      split <;> rfl)

end
end Gacs.Paper.Uniform.Live.Recover.Script

