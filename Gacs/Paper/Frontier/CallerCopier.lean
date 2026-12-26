module

public import Gacs.Paper.Gap15.RimAge
public import Gacs.Paper.Frontier.CallerJoined

/-! §19.11. The two candidate rails used by the same actual tally come from an ordered pair of paid physical writes. Their source preimages and outputs carry the exact same active posted order. -/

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
variable {h : Fin 3} {d r c q v : Time}
variable (strip : j.RimStrip o u b m) (time : u+j.s.high ≤ b)
include strip time

end
end Gacs.Paper.Frontier.Caller

