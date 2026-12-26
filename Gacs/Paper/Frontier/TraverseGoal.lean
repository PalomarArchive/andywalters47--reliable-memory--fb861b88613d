module

public import Gacs.Paper.Frontier.ReachQuick
public import Gacs.Paper.Frontier.AttributionResolve
public import Gacs.Paper.S17.Launch

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal Control
noncomputable section


namespace Traverse
variable {p : Design} {δ : ℝ}

/-- One base is occupied at some time in the last 28 dwells of a
paid waiting window. It must be present with a second base on its
chosen side at some time in the same window, allowing another 22
dwells for a late birth. -/
def cost (j : Stage p δ) : Time := 1000000000*j.M.P.upper
def budget (j : Stage p δ) : Time := 1000000100*j.M.P.upper

def encounter (j : Stage p δ) (x : ℤ) (i : Bool) (a t : Time) :=
  ∃ v ∈ Set.Icc a t, j.present x v ∧ ∃ y, Ten.nearSide j.M.B x i y ∧ j.present y v

def paid (j : Stage p δ) (x : ℤ) (a t : Time) :=
  ∀ y, |y-x| ≤ 3*(j.M.B:ℤ) → ∀ v ∈ Set.Icc a t, Fourteen.guard j.M j.h y v true

/-- Only the unknown long-resident case. Contact in either direction
can pay instead of five full upper dwells with a visible sender. -/
def oldEdge (j : Stage p δ) :=
  ∀ (x : ℤ) (i : Bool) (a t : Time), j.M.P.upper < a →
    a+999999990*j.M.P.upper ≤ t → paid j x a t →
    (∀ u ∈ Set.Icc a t, j.present x u) →
    encounter j x i a t ∨
    ∃ b, a+612*j.M.P.upper ≤ b ∧ b+5*j.M.P.upper ≤ t ∧
      ∀ v, b ≤ v → v ≤ b+5*j.M.P.upper → (j.data x v).kind.live

def Front (j : Stage p δ) :=
  ∀ (x : ℤ) (i : Bool) (a t : Time), j.M.P.upper < a →
    a+cost j ≤ t → paid j x a (t+22*j.M.P.upper) → j.present x t →
    encounter j x i a (t+22*j.M.P.upper)

/-- §20.6, coupled to the exact old §21.8 crossing definition.
No agreement of the two facing observation dates is needed. -/
def EntryGoal : Prop :=
  ∀ {p : Design} {δ : ℝ} (j : Stage p δ), 2*SelfOrg.cost ≤ p.plan.R →
    replenish (shown p.orbit) j.w j.n → Front j → Stage.Attribution.entry j

def FrontGoal : Prop :=
  ∀ {p : Design} {δ : ℝ} (j : Stage p δ), oldEdge j → Front j

def OldGoal : Prop :=
  ∀ {p : Design} {δ : ℝ} (j : Stage p δ), 2*SelfOrg.cost ≤ p.plan.R → oldEdge j
end Traverse

end
end Gacs.Paper.Frontier
