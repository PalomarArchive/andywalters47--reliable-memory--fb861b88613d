module

public import Gacs.Paper.Frontier.ReceiptPull

/-! §19.4. Reduce the receiver value to a low-row carry, a guarded suppression on a real stop call, or the matching old stamped link. Suppression may also represent expired or never received data. -/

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

def closed (s : Level) (v : Ten.Input View) (d : Bool) :=
  let z := v.center.old.latch
  let t := v.center.head.age
  let q := Live.candidate s .guarded t (z.port d)
  z.receiving = true ∧ Live.stop s .guarded t z = true ∧ (q.age.isNone || Live.mask s q) = true

variable {tag : Bool → Source} {d : Bool}

end Post

end
end Gacs.Paper.Frontier.WorkBand.Loading

