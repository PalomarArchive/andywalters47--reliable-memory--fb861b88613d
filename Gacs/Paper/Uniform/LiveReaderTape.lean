module

public import Gacs.Paper.Uniform.LiveReaderSweep

/-! §9.9. A fixed arithmetic tape emits a chain of clocked cases. Advance the prefix price with one postfix addition for each concatenation, so selecting a late instruction needs no deeper stack than selecting an early one. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Script
open Twelve Template Parity
open scoped Classical
noncomputable section
variable {m : ℕ} {D : Sample → Need}
variable {W N Z I G H Y A J : Sample → ℕ}

open Recover.Tree
open Parity.Syntax (spanRow scanRow branch)

variable (n : Form m 39 N) (w : Form m 39 W)

def price (q : Tape) : Form m 48 (fun t => Tape.fee (N t) (W t) q) :=
  let g := n.mul w
  let z := (spanRow g).widen.add (scanRow g)
  let a := (Form.const q.sweeps).mul z.widen
  a.add ((Form.const q.instructions).mul (Parity.Syntax.length w.widen))

def localOp (i : Form m 63 I) (z : Form m 150 Z)
    (a : Register) (e : Recover.Tree.Expr) :
    Wiring m 198 (fun t => applyTo (W t) a e (Z t) (I t)) :=
  let q := (Form.const (e.emit 112).length).mul (Parity.Syntax.length w.widen)
  branch ((z.lt q.widen).widen (e:=196)) (fields w.widen i z (e.emit 112))
    (line a.val (Operation.fixed (.copy (none,112))))

def overlay (q : Tape) (n w u z i : ℕ) (later : Orders) :=
  if z-u < Tape.fee n w q then Tape.emit n w q (z-u) i else later

theorem splitCost (q r : Tape) (n w u z i : ℕ) (later : Orders) :
    overlay (.join q r) n w u z i later =
      overlay q n w u z i (overlay r n w (u+Tape.fee n w q) z i later) := by
  rw [overlay,Tape.priceTogether,Tape.emit,thenJob,overlay,overlay,Nat.sub_sub]
  split_ifs <;> first | rfl | omega

variable {T : Sample → Orders}

def entries (i : Form m 63 I) (z : Form m 148 Z) (q : Tape)
    (paid : Form m 64 A) (later : Wiring m 199 T) :
    Wiring m 199 (fun t => overlay q (N t) (W t) (A t) (Z t) (I t) (T t)) := by
  induction q generalizing A T with
  | empty => exact later.rename (by intro t;simp [overlay,Tape.fee,Tape.sweeps,Tape.instructions])
  | localOp a e =>
    let y := z.sub paid.widen
    let test := y.lt (price n w (.localOp a e)).widen
    exact branch (test.widen (e:=197)) (localOp w i y.widen a e) later
  | collect a =>
    let y := z.sub paid.widen
    let test := y.lt (price n w (.collect a)).widen
    exact branch (test.widen (e:=197)) (broadcast n w i y.widen a).widen later
  | join q r lhs rhs =>
    let next := ((price n w q).widen (e:=63)).append paid
    exact (lhs paid (rhs (next.change (g:=fun t => A t + Tape.fee (N t) (W t) q)
      (by intro _ _;exact Nat.add_comm _ _)) later)).rename
      (by intro t;exact (splitCost q r _ _ _ _ _ _).symm)

end
end Gacs.Paper.Uniform.Live.Recover.Script

