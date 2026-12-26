module

public import Gacs.Paper.Uniform.LiveParityFrames

/-! §§9.9,19.1. Compile the two address scans, eight checks
and all transfers to the existing per-site gate terms, with no
height or data-dependent program generation. -/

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

variable {A : Sample → Shape} {I Z J L : Sample → ℕ}
    (a : Frames m A I)

def loadCost : Form m 44 (fun t => (A t).loadCost) :=
  (scanRow a.size).add (Form.const 1)

def valueCost : Form m 48 (fun t => (A t).valueCost) :=
  (reducePrice a).add (Form.const 1)

def checkCost : Form m 49 (fun t => (A t).checkCost) :=
  (valueCost a).add (loadCost a).widen

def duration : Form m 52 (fun t => (A t).duration) :=
  (Form.const 1).add ((loadCost a).widen.add ((Form.const 8).mul (checkCost a)))

def loadRow (z : Form m 153 Z) :
    Wiring m 183 (fun t => (A t).load (Z t) (I t)) :=
  Wiring.choose ((z.lt (scanRow a.size).widen).widen (e:=181))
    (normalizeRow a (F:=fun t => (A t).input) a.fromSlot z.widen a.data)
    (line held (Operation.fixed (.copy (none,result))))

def storeRow (j : Form m 155 J) (z : Form m 157 Z) :
    Wiring m 183 (fun t => (A t).send (J t) (Z t) (I t)) :=
  let forward := normalizeRow a (F:=fun t => (A t).transport)
    (Form.const ready) z.widen a.back
  let dst := Wiring.write (d:=145) Wiring.clear a.toSlot (Operation.fixed (.copy (none,result)))
  let access := Wiring.choose (a.which.eq j.widen) dst.widen Wiring.clear
  Wiring.choose ((z.lt (scanRow a.size).widen).widen (e:=181)) forward access.widen

def callRow (j : Form m 155 J) (z : Form m 154 Z) :
    Wiring m 196 (fun t => (A t).row (J t) (Z t) (I t)) :=
  let val := branch ((z.lt (reducePrice a).widen).widen (e:=193))
    (reduceRow a j z) (line ready (Operation.fixed (.copy (none,result))))
  let dest := storeRow a j (z.sub (valueCost a).widen).widen
  branch ((z.lt (valueCost a).widen).widen (e:=194)) val dest.widen

def runRow (z : Form m 152 Z) :
    Wiring m 196 (fun t => (A t).program (Z t) (I t)) :=
  let u := z.sub (loadCost a).widen
  let j := u.div (checkCost a).widen
  let phase := u.mod (checkCost a).widen
  let step := callRow a j.widen phase
  branch ((z.lt (loadCost a).widen).widen (e:=194)) (loadRow a z.widen).widen step

def phaseRow (lo : Form m 146 L) (z : Form m 151 Z) :
    Wiring m 196 (fun t => (A t).phase (L t) (Z t) (I t)) :=
  let first := Wiring.write (d:=145) Wiring.clear lo
    (Operation.copy (Link.home a.fromSlot.widen))
  branch ((z.lt (Form.const 1)).widen (e:=194)) first.widen (runRow a (z.sub (Form.const 1)))

end Syntax


end
end Gacs.Paper.Uniform.Live.Parity

