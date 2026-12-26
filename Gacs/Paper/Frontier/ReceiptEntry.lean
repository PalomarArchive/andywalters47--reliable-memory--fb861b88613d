module

public import Gacs.Paper.Frontier.WorkBandWitness

/-! §19.4 → Legalize. Three scalar rails on the same pitch, observed together at Compute entry. The choice of observation can vary between pitches. -/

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

def entry (j : Stage D δ) (o : ℤ) (lo hi : Time) (i : ℕ) (z : Sample) :=
  ∃ t ∈ Set.Icc lo hi, heightAt j o i t = j.s.compute ∧
    ∀ y : Fin 3, (Caller.bank D.toTower j.n (j.h (point j o i) t)).narrow
      (src (dataSlot y)) = Upper.readBit (Desk.narrow (Desk.raw z y.val)) i

end
end Gacs.Paper.Frontier.WorkBand.Loading

