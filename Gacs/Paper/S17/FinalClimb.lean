module

public import Gacs.Paper.S17.FinalFloor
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

/-! §17.2. A lasting unresolved dispute would force an interpolation failure at the real anchors. -/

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


namespace Duel
variable (q : Duel j x k a b)
include q

/-- A 40-step correction budget after stabilization forces
the low signed end to its full cap from the paid anchor at
any selected date with enough subsequent opportunity. -/
theorem raised (r : Bool) (settled : a+2772*j.s.high+j.s.high ≤ u)
    (last : u+80*j.s.high+266*j.s.high ≤ b) :
    up j x k a r u 20 + 20 ≤ up j x k a r b 0 := by
  have fit : reachTick j u 40 ≤ u+80*j.s.high := by
    rw [reachTick]
    norm_num
    exact le_of_eq (by ring)
  have h := q.floor_at r settled 40 fit last 0 (by decide)
  have keep := q.grows r (n:=0) (by decide)
    (settled.trans (le_self_add : u ≤ u+80*j.s.high)) (le_self_add.trans last) le_rfl
  omega

/-- The two tips cannot both advance that far if the outer
clocks have compatible ages. No join in the previous dwell
or prescribed sequence of corrections is assumed. -/
theorem cannot_fit (settled : a+2772*j.s.high+j.s.high ≤ u)
    (last : u+80*j.s.high+266*j.s.high ≤ b) :
    up j x k a true u 20 + up j x k a false u 20 < -41 := by
  have l := q.raised true settled last
  have r := q.raised false settled last
  have full : b ∈ Set.Icc a b := ⟨le_self_add.trans q.period,le_rfl⟩
  have gap := q.separate full
  have h := q.stable full
  dsimp only at h gap
  have end₀ : up j x k a true b 0 + up j x k a false b 0 ≤ -3 := by
    by_cases c : axis (plate j x a k) < axis (plate j x a (k+1)) <;>
      simp [up,signed,resolve,c,tooth] <;> omega
  omega
end Duel
end Chain
end Stage

end
end Gacs.Paper.Frontier

