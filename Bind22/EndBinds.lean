module

public import Bind22.EndFound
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

/-! The ties hold throughout the life of the newborn. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d}

/-- `SeedRight` without the limit of three dwells. -/
def BindRight (e : j.RecoveryWindow) (r : Rims j.s) (v G : Time) : Prop :=
  ∀ u b T, Restored j.A (Seventeen.baseAt j.A e.y (r.L+21)) false u b T → v+26*j.s.high ≤ b → T ≤ G →
    e.Own_w (r.L+21) b → ∀ z ∈ Set.Icc b T, ∀ k, r.L-1 ≤ k → k < r.L+21 → e.tied k z

/-- `SeedLeft` without the limit of three dwells. -/
def BindLeft (e : j.RecoveryWindow) (r : Rims j.s) (v G : Time) : Prop :=
  ∀ u b T, Restored j.A (Seventeen.baseAt j.A e.y (r.R-22)) true u b T → v+26*j.s.high ≤ b → T ≤ G →
    e.Own_w (r.R-22) b → ∀ z ∈ Set.Icc b T, ∀ k, r.R-22 ≤ k → k < r.R → e.tied k z
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Gap15
open Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal

/-- A member born at the 22nd pitch of a wide end opening from its neighbour nearer the lip is
tied through to the lip as long as it stands. Only the membership of the outside is assumed. -/
def EndBinds : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r → ∀ r' : Rims j.s, e.WideEnd r' →
      e.heldFlanks r' a (dusk55 j v) →
      (r'.R = j.s.Q → e.BindRight r' v (dusk55 j v)) ∧ (r'.L = 0 → e.BindLeft r' v (dusk55 j v))

theorem seeds_of_binds (h : EndBinds) : EndSeeds := fun g j init e req _ _ _ _ _ rem r' shape held =>
  have both := h g j init e req rem r' shape held
  ⟨fun hR u b T born lo hi own z hz _ => both.1 hR u b T born lo hi own z hz,
    fun hL u b T born lo hi own z hz _ => both.2 hL u b T born lo hi own z hz⟩

/-- `early_found` in FRESH's form of the input. -/
theorem early_found_of_binds (span : HitTwelve) (rim : RimNever) (binds : EndBinds)
    (g : Goal) (j : Stage (Assembly.receiver.design g) g.val) (init : j.startBirth) (e : j.RecoveryWindow) (req : need e)
    {i : ℕ} {v a b : Time} {r : Rims j.s} (rem : e.Remaining i v a b r) (near : nearEnds e) (off : ¬brink e) :
    ∃ r' : Rims j.s, e.WideEnd r' ∧ e.heldFlanks r' a (dusk55 j v) ∧ j.Swept e.y r' (eve_w j v) (dusk55 j v) ∧
      ∃ m, 1 ≤ m ∧ m ≤ 990 ∧ e.quietAt r' v ∅ m ∧ slot j v (m+4)+3700*j.s.high ≤ dusk55 j v :=
  early_found span rim (seeds_of_binds binds) g j init e req rem near off
end Gacs.Paper.Frontier.GTargets
