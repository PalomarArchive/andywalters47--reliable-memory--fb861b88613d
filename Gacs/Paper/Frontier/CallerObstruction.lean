module

public import Gacs.Paper.Frontier.CallerConsecutive

/-! §§16.4,19.5,20.2. A repeated accepted packet after a clear run needs a retiring site at the first high row, or an actual Wipe broadcast or two incorrect tally inputs outside any two nominated 21-site intervals. This is a necessary-condition result, not absence of those alternatives. -/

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

def against (e : j.Pending) (w b : Time) :=
  ∀ (i : Ten.Input j.U.S), i.center = e.readAt w → ∀ (coin : Bool) (base : Fin 2 → ℕ),
    failed a j e.y (seedAt j.s w) b (coin,j.U.Tr i) base

end
end Gacs.Paper.Frontier.Caller

