module

public import Gacs.Paper.Frontier.WorkBandAllJobs
public import Gacs.Paper.Frontier.WorkBandChoice

/-! §19.5 with §16.4. The retirement conclusion of WorkBandAllJobs, which rests on the two-pass choice. Name and statement unchanged. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}


namespace Cycle
open Stage.Pending Loading


open Live.Recover
open scoped Control
open Caller.Field
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
    (b : Stretch j o lo hi pivot)

include b

theorem trueRetirement : ¬ Doom.dissent j o hi :=
  together a j b (actualFeeds a j b)
end Cycle

end
end Gacs.Paper.Frontier.WorkBand
