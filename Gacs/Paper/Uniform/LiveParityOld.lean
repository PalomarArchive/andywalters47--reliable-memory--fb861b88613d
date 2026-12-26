module

public import Gacs.Paper.Uniform.LiveParityTerms

/-! §19.3. Compile the payload load address. Rank and the
check permutation use the actual short-group count, including
the transition to full groups. -/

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

variable {D : Sample → Need} {X P G J K : Sample → ℕ}
    (u : Demand m 144 D)

def isRight (a : Need) := decide (a.scope.number = 2)

def rightSide : Flag m 148 (fun t => isRight (D t)) :=
  Test.flag (u.scope.eq (Form.const 2))

def nearEnd (x : Form m 149 X) {B : Sample → Bool} (s : Flag m 149 B) :
    Form m 152 (fun t => Stripes.half (Height.half (D t).level) (B t) (X t)) :=
  let w := (Form.const 2).mul (halfSize u)
  let g := (w.sub (Form.const 1)).widen.sub x
  Form.choose (Flag.yes s).widen g x.widen

def groupNo : Form m 66 (fun t => (D t).addr.toNat / (54*(D t).level.P) / (D t).level.P) :=
  ((coord u).div (fieldWidth u).widen).div (groupWidth u).widen

def stripeNo : Form m 66 (fun t => (D t).addr.toNat / (54*(D t).level.P) % (D t).level.P) :=
  ((coord u).div (fieldWidth u).widen).mod (groupWidth u).widen

def bitNo : Form m 65 (fun t => (D t).addr.toNat % (54*(D t).level.P)) :=
  (coord u).mod (fieldWidth u).widen

def index (n : Form m 66 X) (g : Form m 66 G) (j : Form m 66 J) :
    Form m 76 (fun t => Stripes.logical (X t) (J t) (G t)) :=
  let off := (Form.const 8).mul j
  let inside := Test.both ((off.le g.widen).widen (e:=71))
    (g.widen.lt (off.add (Form.const 8)))
  let high := off.add (g.sub n)
  let low := n.widen.add (g.widen.sub off)
  let body := Form.choose inside low.widen g.widen
  Form.choose (n.le g).widen high.widen body.widen

def original (p : Form m 66 P) (g : Form m 66 G) (j : Form m 66 J) (k : Form m 65 K) :
    Form m 76 (fun t => Stripes.data (P t) (G t) (J t) (K t)) :=
  let a := (Form.const 8).mul p
  let h := Form.minimum g.widen a
  let beg := (Form.const 54).mul ((g.mul p).widen.sub h)
  let short := Test.both (g.widen.lt a) (g.widen.lt ((Form.const 8).mul j))
  let lane := Form.choose short (j.sub (Form.const 1)).widen j.widen
  let off := (Form.const 54).mul lane
  let bit := k.widen.div p
  (beg.add off).add bit.widen

def oldAt : Form m 155 (fun t => Layout.input (D t).level.P (54*(D t).level.P)
    (D t).input.start (Height.half (D t).level) (isRight (D t)) (D t).addr.toNat) :=
  let a := original (groupWidth u).widen (groupNo u) (stripeNo u) (bitNo u)
  let b := nearEnd u a.widen (rightSide u).widen
  let c := (groupWidth u).widen.mul b
  let k := (bitNo u).mod (groupWidth u).widen
  (u.input.start.widen.add c).add k.widen

end Syntax


end
end Gacs.Paper.Uniform.Live.Parity

