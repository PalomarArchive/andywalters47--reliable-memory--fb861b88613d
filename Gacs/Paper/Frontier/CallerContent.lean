module

public import Gacs.Paper.Frontier.CallerBasis

/-! §19.11. At each encoding window the actual low input is the
same bit, the value of Hold XOR the retained correction operand at first
Process entry at that address. The other registers can start arbitrarily. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Caller
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Live.Parity
open Live.Caller (outcome)
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
open Stage.Ballot (ageAt sourceAt)
open Fifteen
variable {x : ℤ} {u b t w z : Time}
open Stage
open Live.Caller.Last (slot firing valid provides)
variable {o : ℤ} {i : ℕ} {l : Fin 3} {bit : Bool}
namespace Field
variable {start finish : ℕ} {q v d r : Time}
variable (ray : Survey a j o u b m)
open Live.Caller.PulseIO (opening ops)
open Live.Parity.Pulse
variable {f : ℕ → Orders} {k : ℕ}
open Live.Caller.PulseIO (phase)
open Live.Caller.Last (row hasSlot)
variable {z₀ : ℕ}
variable (awake : ¬wipe a j o u b)
variable (on : i < j.s.Q)

open Live.Caller.Panel
open Live.Systematic

def inputs (o : ℤ) (u b : Time) (g : Fin (Height.checks j.s)) (k : Scalar.Bits j.s a.degree) :=
  let i := Scalar.index j.s g.val k.val
  if i ≤ stem Access.fixed j.s then captured a j o u b i else false

include ray awake

end Field

end
end Gacs.Paper.Frontier.Caller

