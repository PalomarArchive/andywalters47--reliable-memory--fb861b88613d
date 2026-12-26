module

public import Gacs.Paper.Uniform.LiveReaderQuiz

/-! §§9.9, 19.5. An instruction operand can compute the actual numerical encoding of a packed constant or a level-dependent fixed state. Products and bit widths are charged in this term. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Script
open Twelve Template Parity
open scoped Classical
noncomputable section
variable {m : ℕ} {D : Sample → Need}
variable {W N Z I G H Y A J : Sample → ℕ}

open Frontier
variable {α β : Sample → Type} {d e : ℕ}

structure Token (m d : ℕ) (fmt : ∀ t, Binary.Format (α t)) (v : ∀ t, α t) where
  radix : Form m d (fun t => 2^(fmt t).width)
  value : Form m d (fun t => numberOf (fmt t) (v t))

namespace Token
variable {f : ∀ t, Binary.Format (α t)} {g : ∀ t, Binary.Format (β t)}
    {a : ∀ t, α t} {b : ∀ t, β t}
def widen (p : Token m d f a) (h : d ≤ e := by decide) :
    Token m e f a := ⟨p.radix.widen h,p.value.widen h⟩

def cons (p : Token m d f a) (r : Token m (d+1) g b) :
    Token m (d+1) (fun t => Binary.pair (f t) (g t)) (fun t => (a t,b t)) :=
  ⟨(p.radix.scale r.radix).change (by intro _ _; exact (pow_add _ _ _).symm),
   (p.value.append (p.radix.scale r.value)).change
     (by intro _ _;exact (numberOf_pair _ _ _ _).symm)⟩

def fixed {B : Type} (fmt : Binary.Format B) (v : B) :
    Token m (d+1) (fun _ => fmt) (fun _ => v) :=
  ⟨Form.const _,Form.const _⟩

def numeric (n : Form m 20 N) (u : ∀ t, Fin (N t)) (z : ∀ t, (u t).val = 0) :
    Token m 24 (fun t => Binary.number (N t)) u :=
  ⟨n.radix.widen,(Form.const 0).change (by intro t _;rw [numberOf_fin,z])⟩

variable {q : Sample → Level} (v : Desk.Scale m q)

def middle : Token m 24 (fun t => Binary.address (q t)) (fun t => centerAddress (q t)) :=
  let c := v.q.div (Form.const 2)
  let d := (Form.const 2).mul v.q
  ⟨v.fiveQ.radix.widen,(c.add d).widen.change (by
    intro t _
    rw [numberOf_addr]
    change _ = (((q t).Q:ℤ)/2 + 2*(q t).Q).toNat
    omega)⟩

end Token

end
end Gacs.Paper.Uniform.Live.Recover.Script

