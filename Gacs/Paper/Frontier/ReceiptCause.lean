module

public import Gacs.Paper.Frontier.ReceiptTraffic

/-! §19.4. On a trace from an unopened port, every credited memory location has a corresponding transfer on this trace. Preserved data alone would not suffice for the strict delivery predicate. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section
open Fourteen Fifteen Stage Stage.Ballot
open Systematic
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}

namespace Post

def funded (s : Level) (d : Bool) (z : Latch) :=
  if z.receiving then (z.port d).age.isSome else covered s d z

def account (s : Level) (d : Bool) (z : Latch) (v : Time) (tag : Source) :=
  funded s d z = true → ∃ u p, tag = .port u p ∧ u ≤ v

variable {s : Level} {z : Latch} {x : Ten.Input View} {v : Time} {d : Bool} {tag : Source}

end Post

end
end Gacs.Paper.Frontier.WorkBand.Loading

