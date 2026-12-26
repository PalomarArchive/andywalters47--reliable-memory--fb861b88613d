module

public import Gacs.Paper.Uniform.LiveGather

/-! I → F. Actual literal expressions for the three old
command digits, their voted concatenation and the broadcast
of the final order. The source retains the proven old digit
at each active address. Correct arrival time remains a
physical history obligation. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Access
open Nine Twelve Template
open scoped Classical Template.Eval
noncomputable section

variable (m : ℕ)

def point : Test m 67 (fun x => (current x).head.addr == (beginAt x:ℤ)) :=
  Test.adjust ((ordinal m).eq (start m).widen) (by
    intro x _
    rw [addr,beq_iff_eq]
    have := positive x
    omega)

def before : Test m 66 (fun x => (current x).head.addr < (beginAt x:ℤ)) :=
  Test.adjust ((ordinal m).lt (start m).widen) (by
    intro x _
    rw [addr]
    have := positive x
    omega)

def echo (x : Sample) :=
  if (current x).head.addr == (beginAt x:ℤ) then (current x).old.votes.joined
  else (side (decide ((current x).head.addr < (beginAt x:ℤ))) x).old.votes.broadcast

def spread : Form m 71 echo :=
  let a := Form.choose (p := fun x => (current x).head.addr < (beginAt x:ℤ))
    (before m).widen (neighbor m true) (neighbor m false)
  (Form.choose (p := fun x => (current x).head.addr == (beginAt x:ℤ))
    (point m).widen (oldJoined m).widen a).change (by
      intro x _
      by_cases k : (current x).head.addr < (beginAt x:ℤ) <;> simp [echo,k])

def full (x : Sample) := (now x).tail && decide ((beginAt x:ℤ) ≤ (current x).head.addr ∧
    (current x).head.addr < (beginAt x + Store.wide x.s:ℕ))

def value (x : Sample) :=
  (elect (current x).old.votes.command).toNat +
    2*((side true x).old.votes.joined % 2^(Store.wide x.s-1))

def shift : Form m 70 value :=
  Form.add (winner m).widen
    ((Form.const 2).mul ((nextJoined m).mod (half m).widen))

variable (p : Plan)

def command (r : Fin 3) : Flag m 72 (fun x => (p.call x).effect.mail.votes.command r) :=
  (Flag.choose (Flag.yes (capture m r)) (output m).widen (savedBit m r).widen).change (by
    intro _ _
    rfl)

end
end Gacs.Paper.Uniform.Live.Access
