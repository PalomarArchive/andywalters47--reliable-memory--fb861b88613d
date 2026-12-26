module

public import Gacs.Paper.S17.Relight.SupportUse
public import Gacs.Paper.S17.Relight.SlotDischarge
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

/-! §17.2. Pursue a physical cause across the entire service band. -/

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



/-- The sample columns themselves, with the original local guards
and continuous membership throughout. -/
def occupied (e : j.RecoveryWindow) (a b : Time) :=
  ∀ k < j.s.Q, MemberRun j.A (Seventeen.baseAt j.A e.y k) a b

/-- A real adjacent pair within the aperture or at its lips,
never linked between the mature date and the observation date.
The bad pair need not be the same on different slots. -/
def splitPair (e : j.RecoveryWindow) (r : Rims j.s) (a t : Time) :=
  ∃ k, k+1 < j.s.Q ∧ r.L ≤ k+1 ∧ k < r.R ∧
    ∀ z ∈ Set.Icc (a+41*j.s.high) t, ¬joint j.A e.y z k

/-- A changing band pays a physical loss or an actual entry.
With no change, exterior loss, a central failed bid or this whole
interval of separation on an occupied row are the remaining cases. -/
inductive Event (e : j.RecoveryWindow) (r : Rims j.s) (v a b u : Time) : Prop
  | outside (bad : ¬e.safeMouth r v a b (j.warmEnd u r))
      (out : ¬e.planted r a (j.warmEnd u r))
  | death (k : ℕ) (l : r.L ≤ k) (h : k < r.R)
      (loss : fell j e.y k (purged j.A u) (j.warmEnd u r))
  | entered (held : Chain.stays j e.y r (purged j.A u) (j.warmEnd u r))
      (new : e.arrival r (purged j.A u) (j.warmEnd u r))
  | bid (row : Support.Fixed j e.y r (purged j.A u) (j.warmEnd u r))
      (issue : Chain.LostBid j e.y r (purged j.A u) (j.warmEnd u r))
  | pair (row : e.occupied (purged j.A u) (j.warmEnd u r))
      (issue : e.splitPair r (purged j.A u) (j.observeAt u r))

/-- §17.2 → GTargets.service → relight. The individual slot works
unless one actual event is present. The fixed-band exposure and
mature meeting results should remove the old link and warmConflict
assumptions. The open work is to bound the listed events on the
same history or recover through them. End strikes remain separate. -/
def EventGoal : Prop :=
  ∀ {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow}
    {i : ℕ} {v a b : Time} {r : Rims j.s} {n : ℕ},
    e.Urgent i v a b → funded j.s → j.startBirth → 400000000 ≤ p.plan.R →
    e.Lane r → n < 1100 → e.lit v ∨ e.Event r v a b (slot j v n)
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
