module

public import Gacs.Paper.S17.Relight.EventUse
public import Gacs.Paper.S17.Relight.SlowPin
public import Gacs.Paper.Frontier.ShelterBindGoal
public import Gacs.Paper.Frontier.CensusUse
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! relight's exact statement from four named inputs. A slot is calm if no exterior loss, no
interior loss, no arrival and no failed bid falls in it. One calm slot whose neighbours have all met
finishes the row. Nothing here proves the four inputs.
Strikes 20 or 21 pitches wide are separate: in simulation a lip on each side can also fall, and then
no opening of at most 21 pitches holds all the losses, so CalmSlot is not claimed for them. -/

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
namespace RecoveryWindow
variable {e : j.RecoveryWindow}

/-- Nothing in the band or at its two sides changes in this slot, and no bid fails. -/
structure Calm (e : j.RecoveryWindow) (r : Rims j.s) (a u : Time) : Prop where
  outside : e.planted r a (j.warmEnd u r)
  held : ∀ k, r.L ≤ k → k < r.R → ¬fell j e.y k (purged j.A u) (j.warmEnd u r)
  same : ¬e.arrival r (purged j.A u) (j.warmEnd u r)
  bids : ¬Chain.LostBid j e.y r (purged j.A u) (j.warmEnd u r)

/-- A calm slot leaves only one obstruction: a full row with a pair that never met. -/
theorem Calm.lit_or_split {r : Rims j.s} {n : ℕ} (q : e.Urgent i v a b) (f : funded j.s)
    (init : j.startBirth) (big : 400000000 ≤ p.plan.R) (shape : e.Lane r) (index : n < 1100)
    (c : e.Calm r a (slot j v n)) :
    e.lit v ∨ (e.occupied (purged j.A (slot j v n)) (j.warmEnd (slot j v n) r) ∧
      e.splitPair r (purged j.A (slot j v n)) (j.observeAt (slot j v n) r)) := by
  rcases events q f init big shape index with done|bad
  · exact .inl done
  cases bad with
  | outside _ out => exact absurd c.outside out
  | death k l h loss => exact absurd loss (c.held k l h)
  | entered _ new => exact absurd new c.same
  | bid _ issue => exact absurd issue c.bids
  | pair row issue => exact .inr ⟨row,issue⟩
end RecoveryWindow
end Stage

namespace GTargets
open Stage Stage.RecoveryWindow

/-- Two struck pitches are at least 19 apart, so the strike is 20 or 21 wide. -/
def wide {D : Design} {δ : ℝ} {j : Stage D δ} (e : j.RecoveryWindow) : Prop :=
  ∃ k l, l < j.s.Q ∧ e.scar k ∧ e.scar l ∧ k+19 ≤ l

/-- Input 1. A strike of at most 19 pitches has a calm slot within the budget. -/
def CalmSlot : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r →
      ¬e.nearEdge → ¬wide e → ¬e.lit v → ∃ r', e.Lane r' ∧ ∃ n < 1100, e.Calm r' a (slot j v n)

/-- Input 2. On a full row that nothing disturbs for a slot, all neighbours meet. -/
def CalmMeets : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r →
      ∀ r', e.Lane r' → ∀ n < 1100, e.Calm r' a (slot j v n) →
      e.occupied (purged j.A (slot j v n)) (j.warmEnd (slot j v n) r') →
      ¬e.splitPair r' (purged j.A (slot j v n)) (j.observeAt (slot j v n) r')

/-- Input 3. The strike lies within 45 pitches of an end of the row. -/
def NearEnd : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r →
      e.nearEdge → e.lit v

/-- Input 4. The strike is 20 or 21 pitches wide and away from the ends. -/
def WideStrike : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r →
      ¬e.nearEdge → wide e → e.lit v

/-- The exact relight statement. -/
theorem actual_of_four (one : CalmSlot) (two : CalmMeets) (three : NearEnd)
    (four : WideStrike) : actualOn ‹_› := by
  intro g j init e req i v a b r rem _ _ _ _ _
  by_cases edge : e.nearEdge
  · exact three g j init e req rem edge
  by_cases w : wide e
  · exact four g j init e req rem edge w
  by_contra dark
  obtain ⟨r',shape,n,idx,calm⟩ := one g j init e req rem edge w dark
  rcases calm.lit_or_split rem.toUrgent (Stage.paid (Assembly.receiver.room g) j) init
    (le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)) shape idx with done|⟨row,cut⟩
  · exact dark done
  exact two g j init e req rem r' shape n idx calm row cut
end GTargets
end
end Gacs.Paper.Frontier
#print axioms Gacs.Paper.Frontier.GTargets.actual_of_four
