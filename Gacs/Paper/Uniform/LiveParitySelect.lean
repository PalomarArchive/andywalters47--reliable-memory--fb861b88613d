module

public import Gacs.Paper.Uniform.LiveParityGates

/-! §19.1. The two inputs and destination for every
multiplication are compiled at the real round number, including
the zero contribution in a displaced parity position. -/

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

variable {N J W Q R I : Sample → ℕ}

def reciprocal (r : Form m 156 R) (i : Form m 158 I) :
    Gates m 168 (fun t => reciprocalOps (R t)) I :=
  let a : Gates m 166 (fun _ => ⟨constant single,constant single,inverse⟩) I :=
    ⟨(fillBit (unitBit i)).widen,(fillBit (unitBit i)).widen,Form.const inverse⟩
  let b : Gates m 164 (fun _ => ⟨fromSlot inverse,fromSlot inverse,inverse⟩) I :=
    ⟨Operation.fixed (.copy (none,inverse)),Operation.fixed (.copy (none,inverse)),Form.const inverse⟩
  let c : Gates m 164 (fun _ => ⟨fromSlot inverse,fromSlot denominator,inverse⟩) I :=
    ⟨Operation.fixed (.copy (none,inverse)),Operation.fixed (.copy (none,denominator)),Form.const inverse⟩
  let s := Gates.choose (((r.mod (Form.const 2)).eq (Form.const 1)).widen (e:=164)) b c
  Gates.choose ((r.eq (Form.const 0)).widen (e:=166)) a s

def finish (n : Form m 157 N) (q : Form m 157 Q) (src : ℕ) (_i : Form m 158 I) :
    Gates m 163 (fun t => ⟨raw (N t) (Q t) src,fromSlot numerator,weighted⟩) I :=
  let read := Operation.fixed (m:=m) (d:=160) (.copy (none,src))
  let op := Operation.choose ((q.lt n).widen (e:=161)) read (Operation.fixed (.fill false))
  ⟨op.rename (by intro t _;unfold raw;split <;> rfl),
    Operation.fixed (.copy (none,numerator)),Form.const weighted⟩

def weightedOps (w : Form m 155 W) (n : Form m 155 N) (j : Form m 155 J)
    (q : Form m 155 Q) (src : ℕ) (r : Form m 155 R) (i : Form m 158 I) :
    Gates m 178 (fun t => weightOps (W t) (N t) (J t) (Q t) src (R t)) I :=
  let a := issueCoeff n.widen j.widen q.widen r.widen numerator i
  let b := issueCoeff n.widen j.widen (n.add j).widen (r.sub (Form.const 9)) denominator i
  let c := reciprocal (r.sub (Form.const 18)) i
  let d := finish n.widen q.widen src i
  let h : Gates m 170 (fun _ => ⟨fromSlot weighted,fromSlot inverse,contribution⟩) I :=
    ⟨Operation.fixed (.copy (none,weighted)),Operation.fixed (.copy (none,inverse)),
      Form.const contribution⟩
  let g := (Form.const 18).add ((Form.const 2).mul w)
  let f := Gates.choose ((r.widen.eq g).widen (e:=170)) d.widen h
  let tail := Gates.choose ((r.widen.lt g).widen (e:=172)) c.widen f
  let frac := Gates.choose ((r.lt (Form.const 18)).widen (e:=174)) b.widen tail
  Gates.choose ((r.lt (Form.const 9)).widen (e:=176)) a.widen frac

end Syntax


end
end Gacs.Paper.Uniform.Live.Parity

