module

public import Gacs.Paper.S17.TipCharge
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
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

/-! §17.2 → §20.2. Actual service episodes imply the local recovery input to the completed-pair clock. -/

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
variable (e : j.RecoveryWindow)

/-- Only an exceptional end requires an explicit age check.
The inward-positioned survivor is unique, the two ends cannot
both be exceptional, and the added margin uses only real
physical calls through the first generation on each pitch. -/
def paidSite (a : Time) (r : Rims j.s) :=
  j.RepairSite e.y a r ∧ ∀ k < j.s.Q, outer j.s k → e.tipInjury k →
    ∃ m, m+6880000+j.s.Q/2+1 ≤ j.s.U ∧
      j.shoulderBudget e.y (decide (k ≠ 0)) (purged j.A a) (j.warmEnd a r) m

/-- The local proof still needs a paid site, possibly after
restarts. The site inputs are the actual Purge, service, and
one final seam plus the exceptional end age. The outer pair
never supplies an assumed complete post-incident row. -/
def placement :=
  ∀ {i v a b}, Core j.s i → e.impact v → e.Landing i v a b →
    v+60000000*j.s.high < e.v →
    j.pitchGuard e.y (v+20*j.s.high) (v+60000000*j.s.high) →
    (∀ w ∈ Set.Icc a (v+60000000*j.s.high),
      j.StripOn e.y i 100000000 w ∧ j.belowAtOn e.y i w) →
    ∃ (u : Time) (r : Rims j.s), v ≤ u ∧ j.warmEnd u r ≤ v+60000000*j.s.high ∧
      e.paidSite u r

/-- Every genuine episode at the indicated time supplies the
two ordinary dwells needed by the decoder proof, without a
prior assertion of an entire matching period after recovery. -/
theorem relight_from_placement (f : funded j.s) (work : e.placement) : e.Relight := by
  intro i v a b c hit land room tests segment
  obtain ⟨u,r,start,cost,site,tip⟩ := work c hit land room tests segment
  have safe := watch_attempt hit room start cost
  have after := observation_starts (j:=j) (r:=r) start
  have endAt : j.observeAt u r + 2*j.s.high ≤ v+60000000*j.s.high :=
    observe_end.le.trans cost
  refine ⟨j.observeAt u r, after,endAt,?_⟩
  intro t h
  have date : t ∈ Set.Icc (j.observeAt u r) (j.warmEnd u r) :=
    ⟨h.1,h.2.le.trans observe_end.le⟩
  have bt := (land.drySide.le.trans le_self_add).trans (after.trans h.1)
  exact land.one_period f c room ⟨bt,date.2.trans cost⟩
    (site.domain f safe date)
    (fun k on out touch => site.tip_charge f safe on out (tip k on out touch) date)

end RecoveryWindow

end Stage

end
end Gacs.Paper.Frontier
