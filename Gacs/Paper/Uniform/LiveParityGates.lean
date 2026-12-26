module

public import Gacs.Paper.Uniform.LiveParityStack

/-! §§9.9,19.1. Literal instructions for a field multiplier's
input selection. Even the numerical coefficient row is selected
by a bit index in the program, never by an encoding oracle. -/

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

variable {I : Sample → ℕ} {A B : Sample → Inputs} {C : Sample → Bool}

def fillBit (x : Flag m (d+1) C) : Operation m (d+2) (fun t => .fill (C t)) :=
  ⟨(Form.const 1).add x,fun _ => Link.fixed (none,0)⟩

structure Gates (m d : ℕ) (A : Sample → Inputs) (I : Sample → ℕ) where
  first : Operation m d (fun t => (A t).a (I t))
  last : Operation m d (fun t => (A t).b (I t))
  dest : Form m d (fun t => (A t).dest)

def Gates.widen (a : Gates m d A I) (h : d ≤ k := by decide) : Gates m k A I :=
  ⟨a.first.widen h,a.last.widen h,a.dest.widen h⟩

def Gates.choose {p : Sample → Prop} [DecidablePred p]
    (c : Test m d p) (x : Gates m d A I) (y : Gates m d B I) :
    Gates m (d+2) (fun t => if p t then A t else B t) I :=
  ⟨(Operation.choose c x.first y.first).rename (by intro t _;split <;> rfl),
    (Operation.choose c x.last y.last).rename (by intro t _;split <;> rfl),
    Form.branch c Inputs.dest x.dest y.dest⟩

variable {N J X H R : Sample → ℕ}

def unitBit (i : Form m 158 I) : Flag m 162 (fun t => single (I t)) :=
  Test.flag (i.eq (Form.const 0))

def literalBit (x : Form m 158 X) (i : Form m 158 I) :
    Flag m 160 (fun t => digit (X t) (I t)) :=
  (x.add (Form.const 1)).bitAt i.widen

def factorBit (n : Form m 157 N) (j : Form m 158 J) (x : Form m 158 X)
    (h : Form m 157 H) (i : Form m 158 I) :
    Flag m 167 (fun t => factor (N t) (J t) (X t) (H t) (I t)) :=
  let one := unitBit i
  let bit := literalBit x i
  let more := literalBit (n.add h) i
  let sum := Flag.neg (Flag.beq bit more)
  let equal := h.widen.eq j
  (Flag.choose (equal.widen (e:=165)) one.widen sum).change (by
    intro t _
    have f (a b : Bool) : (!(a == b)) = (a ^^ b) := by cases a <;> cases b <;> rfl
    simp only [factor,f])

def issueCoeff (n : Form m 157 N) (j : Form m 158 J) (x : Form m 158 X)
    (r : Form m 156 R) (dst : ℕ) (i : Form m 158 I) :
    Gates m 170 (fun t => coeffOps (N t) (J t) (X t) dst (R t)) I :=
  let first : Gates m 168 (fun t => ⟨constant (digit (X t)),constant single,dst⟩) I :=
    ⟨(fillBit (literalBit x i)).widen,(fillBit (unitBit i)).widen,Form.const dst⟩
  let extra : Gates m 168 (fun t => ⟨constant (factor (N t) (J t) (X t) (R t-1)),
      fromSlot dst,dst⟩) I :=
    ⟨fillBit (factorBit n j x (r.sub (Form.const 1)) i),
      Operation.fixed (.copy (none,dst)),Form.const dst⟩
  Gates.choose ((r.eq (Form.const 0)).widen (e:=168)) first extra

end Syntax


end
end Gacs.Paper.Uniform.Live.Parity

