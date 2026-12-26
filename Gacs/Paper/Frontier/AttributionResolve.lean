module

public import Gacs.Paper.Frontier.AttributionPath

/-! §20.6 → §21.8. Independent inputs for the unfilled arm gap
and the possible origins of a conflicting color. Both are conditional
on the two reliability tests for the given machine. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.Attribution
open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} (j : Stage p d)

open Twenty.Attribution

def entry : Prop :=
  reliable p.orbit j.trial (j.n+1) j.w →
    ∀ x a, downward j.w j.n x a → controlledUp p.orbit j.w j.n x a →
       Gap p.qread j.w j.n x a

/-- §21.8. A color that lasts on the upper level comes down to this one. -/
def defense : Prop :=
  reliable p.orbit j.trial (j.n+1) j.w → ∀ s, lasts (shown p.orbit) j.w s (j.n+1) → descends (shown p.orbit) j.w s j.n

/-- A visible upper word of each color suffices for the whole defense
at a pitch. A path reaching an exit therefore forces one color on
all recent observations in the common neighborhood. -/
theorem mono {x y : ℤ} {a : ℕ} {v : Time} (h : Path j x a y v)
    {z : ℤ} {r : Time}
    (near : |z-x| + B p.base.plan.R j.n ≤ 2*(B p.base.plan.R (j.n+1):ℤ))
    (seen : seenAt p.qread j.w j.n a z r) :
    (visible p.qread j.w (j.n+1) z r).color 0 = !(j.pigment y v 0) := by
  have mismatch : (visible p.qread j.w (j.n+1) z r).color 0 ≠ j.pigment y v 0 :=
    fun eq => h.facts.2.2 ⟨z,r,near,seen,Twenty.colors eq⟩
  revert mismatch
  cases j.pigment y v 0 <;> cases (visible p.qread j.w (j.n+1) z r).color 0 <;> decide

end
end Gacs.Paper.Frontier.Stage.Attribution
