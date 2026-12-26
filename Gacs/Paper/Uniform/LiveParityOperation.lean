module

public import Gacs.Paper.Uniform.LiveParityProduct
public import Gacs.Paper.Uniform.LiveInstall
public import Gacs.Paper.Uniform.LiveTests

/-! §§9.9, 19.1. Fixed expressions for the outward
operand pulses and the one- or two-destination reduction.
All numerical work uses the charged local language. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}


open Template
open scoped Classical
variable {m : ℕ} {W A B Z I : Sample → ℕ}

def sendTerm (src dst : ℕ) (a : Form m 166 A) (z : Form m 166 Z) (i : Form m 166 I) :
    Operation m 177 (fun x => send src dst (A x) (Z x) (I x)) :=
  let localBit := Test.both (z.eq (Form.const 0)) (a.eq i)
  let fromRight := (i.add z).eq a.widen
  let fromLeft := (a.add z).eq i.widen
  let c := Operation.choose fromLeft (Operation.fixed (.copy (some false,dst)))
    (Operation.fixed .keep)
  let b := Operation.choose (fromRight.widen (e:=173)) (Operation.fixed (.copy (some true,dst))) c
  Operation.choose localBit.widen (Operation.fixed (.copy (none,src))) b

def bitTerm (w : Form m 166 W) (a : Form m 166 A) (b : Form m 166 B) (i : Form m 166 I) :
    Flag m 181 (fun t => atBit (W t) (A t+B t) (I t)) :=
  let half := w.div (Form.const 2)
  let idx := ((a.add b).widen (e:=168)).mod ((Form.const 3).mul half)
  let short := idx.lt w.widen
  let q := Test.flag (i.widen.eq idx)
  let r := Test.flag (i.widen.eq (idx.sub w.widen))
  let s := Test.flag (i.widen.eq (idx.sub half.widen))
  let two := Flag.neg (Flag.beq r s)
  (Flag.choose (short.widen (e:=179)) q.widen two).change (by
    intro t _
    unfold atBit
    dsimp only
    have f (x y : Bool) : (!(x == y)) = (x ^^ y) := by cases x <;> cases y <;> rfl
    rw [f])

def bitMask (w : Form m 166 W) (a : Form m 166 A) (b : Form m 166 B) (i : Form m 166 I) :
    Operation m 183 (fun t => mask (W t) (A t) (B t) (I t)) :=
  Operation.choose (Flag.yes (bitTerm w a b i))
    (Operation.fixed (.and (none,tmpL) (none,tmpR))) (Operation.fixed (.fill false))

def line {v : Sample → Act} {r : ℕ} (j : ℕ) (a : Operation m (r+1) v) :
    Wiring m (r+1) (fun t => write j (v t)) := Wiring.clear.set j a


end
end Gacs.Paper.Uniform.Live.Parity

