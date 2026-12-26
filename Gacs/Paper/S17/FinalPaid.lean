module

public import Gacs.Paper.S17.FinalBond

/-! §17.2. The empty test and survival pay every observation behind a waiting donor. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}
namespace Chain
open RecoveryWindow
variable {r : Rims j.s} {dir : Bool} {n : ℕ} {u : Time}


/-- An empty start leaves no earlier occupant behind
the active interior front. Real grants and the exterior
already cover every other rear observation. -/
theorem StripOn.backed (g : StripOn j x r a b)
    (f : funded j.s) (room : rounds j.A a r.length ≤ b) :
    j.backingAt x a r := by
  refine paid_backing f g.inspect g.current g.young
    (le_trans (by decide) g.L) room g.old ?_
  intro i before _ _ t _ _ n small _ _ past _
  obtain ⟨m,h,live⟩ := past
  unfold Rims.length at before
  have bounds : r.L ≤ r.behind i m ∧ r.behind i m < r.R := by
    cases dir : r.rightward <;> simp [Rims.behind,Rims.addr,dir] <;> omega
  exact False.elim (g.empty _ bounds.1 bounds.2 live)

/-- One simultaneous member contact any time before the
last two covered dwells buys the actual earlier-bond test. -/
theorem StripOn.was_joined (g : StripOn j x r a b)
    (f : funded j.s) (lips : mature j x r a b)
    (gap : r.L < r.R) (before : r.L ≤ k+1) (after : k < r.R)
    (start : a ≤ t) (live : j.heldPair x t k)
    (later : t ≤ u) (stop : t+2*j.s.high ≤ b) :
    j.earlierBond x k a u b :=
  ⟨t,⟨start,later⟩,live.1,live.2.1,live.2.2,.inr (fun _ d =>
    g.single_bond f lips gap before after start live d.1 (d.2.le.trans stop))⟩
end Chain
end Stage

end
end Gacs.Paper.Frontier
