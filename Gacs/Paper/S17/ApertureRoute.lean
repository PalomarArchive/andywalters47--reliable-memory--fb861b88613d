module

public import Gacs.Paper.S17.ApertureRecover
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

/-! §17.2 → §20.2. Reduce guarded recovery to the physical service leaves. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

namespace RecoveryWindow
variable [Gacs.Paper.Frontier.Shift]
variable {e : j.RecoveryWindow}
namespace Urgent
variable (q : e.Urgent i v a b)
include q

/-- A localized placement at an end, a narrow corridor or a
restart is still accepted. No guarantee for another incident
is needed. -/
theorem placed (f : funded j.s) {u : Time} {r : Rims j.s} (start : v ≤ u)
    (cost : j.warmEnd u r ≤ v+60000000*j.s.high) (work : e.paidSite u r)
    (frame : e.framed v (j.observeAt u r)) : e.lit v := by
  obtain ⟨site,tip⟩ := work
  have safe := watch_attempt q.hit q.room start cost
  have after := observation_starts (j:=j) (r:=r) start
  have endAt : j.observeAt u r + 2*j.s.high ≤ v+60000000*j.s.high :=
    observe_end.le.trans cost
  refine ⟨j.observeAt u r, after,endAt,?_,.inl frame⟩
  intro t h
  have date : t ∈ Set.Icc (j.observeAt u r) (j.warmEnd u r) :=
    ⟨h.1,h.2.le.trans observe_end.le⟩
  have bt := (q.land.drySide.le.trans le_self_add).trans (after.trans h.1)
  exact q.land.one_period f q.core q.room ⟨bt,date.2.trans cost⟩
    (site.domain f safe date)
    (fun k on out touch => site.tip_charge f safe on out (tip k on out touch) date)

end Urgent

/-- Physical work remaining. On an actual hit to a tested pitch,
either supply the local obligations for the late interior branch,
or place a directly measured service interval. The second branch
includes ends and early ages. The incidence, geometry, both
timelines and the work all refer to the original physical trajectory. -/
def serviceCases (e : j.RecoveryWindow) :=
  ∀ {i v a b}, e.Urgent i v a b → (∃ k < j.s.Q, e.scar k) →
    (∃ r, e.Rising r v b ∧ e.Service r v a b (v+45490*j.s.high)) ∨
    (∃ u r, v ≤ u ∧ j.warmEnd u r ≤ v+60000000*j.s.high ∧ e.paidSite u r ∧ e.framed v (j.observeAt u r))

/-- The same service cases imply the damaged completed-pair
input of the conditional amplifier. The undamaged tests, as
well as the age and color checks at the unstruck ends, carry
no extra assumptions in the late interior case. -/
theorem recover (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (need : e.serviceCases) : e.recovery := by
  intro i v a b q
  by_cases active : ∃ k < j.s.Q, e.scar k
  · rcases need q active with ⟨r,h,c⟩|⟨u,r,l,h,c,w⟩
    · exact q.served f init big h c
    exact q.placed f l h c w
  push Not at active
  exact q.no_scar f active

end RecoveryWindow

namespace Closed
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
variable {e : j.Closed}

/-- This is the exact lower clock consumed by §20.2. It
remains conditional on obtaining the physical cases above. -/
theorem measured_lower (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (safe : handover j.r j.h)
    (need : e.window.serviceCases) : e.u+j.s.next.low ≤ e.v := by
  exact e.paid_duration big safe (RecoveryWindow.recover f init big need)

end Closed
end Stage

end
end Gacs.Paper.Frontier
