module

public import Gacs.Paper.Uniform.LiveReaderTape

/-! §§9.9, 19.1. Compute the actual duration and select low symbols or consecutive high check symbols at the reader entrance. The field solver falls through into a separately specified terminal segment. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Script
open Twelve Template Parity
open scoped Classical
noncomputable section
variable {m : ℕ} {D : Sample → Need}
variable {W N Z I G H Y A J : Sample → ℕ}

open Recover.Tree
open Parity.Syntax (branch fullCount fieldWidth coord)
variable (u : Demand m 144 D)

def lowField (n : Form m 39 N) (w : Form m 39 W) (src : Form m 144 A) (i : Form m 64 I) :
    Wiring m 154 (fun t => write received.val (.copy (none,band (W t) (N t) (A t) (I t)))) :=
  let lo := (Form.const 2).mul src
  let choice := Form.choose ((i.lt (n.mul w).widen).widen (e:=146))
    lo.widen (lo.add (Form.const 1))
  line received.val (Operation.copy (Link.home choice.widen))

def solveTime (w : Form m 39 W) (n : Form m 38 N) :
    Form m 49 (fun t => decodeTime (N t) (W t)) :=
  (Parity.Syntax.length w.widen).widen.add (price (n.add (Form.const 8)) w Tape.solver)

def first (u : Demand m 144 D) (z : Form m 146 Z)
    {T : Sample → Orders} (tail : Wiring m 199 T) :
    Wiring m 199 (fun t =>
      let q := (D t).level
      let w := 54*q.P
      let n := Height.checks q
      if Z t < decodeTime n w then rawJob w n (D t).input.slot (Z t) (D t).addr.toNat else T t) := by
  let n := (fullCount u).widen (e:=38)
  let w := (fieldWidth u).widen (e:=39)
  let time := Parity.Syntax.length w.widen
  let r := entries (n.add (Form.const 8)) w (Systematic.location u)
    z.widen Tape.solver time.widen tail
  let h := lowField n.widen w u.input.slot (coord u)
  exact (branch ((z.lt time.widen).widen (e:=197)) h.widen r).rename (by
    intro t
    dsimp only
    unfold rawJob thenJob decodeTime overlay
    rw [show (2:ℕ)*4=8 by rfl]
    split_ifs <;> first | rfl | omega)

end
end Gacs.Paper.Uniform.Live.Recover.Script

