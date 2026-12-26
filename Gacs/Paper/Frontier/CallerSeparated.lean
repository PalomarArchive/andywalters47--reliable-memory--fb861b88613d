module

public import Gacs.Paper.Frontier.CallerPair

/-! §§19.1,19.5,19.11 → §20.2. In a clear repeat, unless the first high row has a retiring site, each proposed upper transition conflicts with a Wipe or a pair of physical encoder sources outside the nominated scars. The reserve separates even the first write from the second read. No correctness of the source registers is assumed. -/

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
open Stage Stage.Pending
variable (e : j.Pending) (d : e.Successive w z t)
    (f : Gap15.funded j.s) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (dry : j.clearBand e.y (leadIn j.s w) t) (stop : t ≤ e.v)
include d f room dry stop

def objection (e : j.Pending) (w b : Time) :=
  ∀ (arg : Ten.Input j.U.S), arg.center = e.readAt w → ∀ (coin : Bool) (base : Fin 2 → ℕ),
    ∃ (g : Scalar.Symbols j.s) (k : Scalar.Bits j.s a.degree),
      let i := offset j.s g k
      let y := Nineteen.place j.s e.y i
      ¬Hits base i ∧ ∃ c d r t,
        Origin a j y (seedAt j.s w) b c d r t ∧
        separated a j y i c d r (Scalar.rail j.s g) (Ribbon.symbols j.s a.scale (coin,j.U.Tr arg) g k)

end
end Gacs.Paper.Frontier.Caller

