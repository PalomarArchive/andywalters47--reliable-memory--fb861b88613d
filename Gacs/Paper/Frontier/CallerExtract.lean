module

public import Gacs.Paper.Frontier.CallerRaw

/-! §§19.5,19.11–12 → §20.2. At a real new capture use the
projected physical program from Process through the coded Hold and Finish,
including the genuine decoder fallback. No premise fixes the computed bits. -/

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
set_option maxRecDepth 3600

def result (o : ℤ) (u b : Time) : j.U.S :=
  LetterRead.raw j.s (a.frame.slots j.n) (front j.s (captured a j o u b)) (WidthZero.empty _)

variable (cs : Clip j o u b t m) (capture : Nineteen.captures j.r j.h o t)
include ray awake cs capture

end Field

end
end Gacs.Paper.Frontier.Caller

