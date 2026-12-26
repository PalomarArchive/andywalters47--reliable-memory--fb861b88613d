module

public import Gacs.Paper.S17.FinalRequest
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

/-! §17.2. Supply the real front, with both timer and signed freeze fields. -/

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
/-- Build the tested strip on the actual trace, including the
required controller commitment on every allowed output. -/
def measured (q : Duel j x k a b) (r : Bool) :
    Seventeen.Patch j.s j.M j.h r (resolve j x k a r) a b where
  f := ⟨fun z => markedData (j.cell z).2,fun z => (j.cell z).2.thawWait⟩
  n := 42
  place := pointAt j x k r
  view := signal j x k r
  checks i on := (q.life _ (Nat.lt_of_succ_lt (q.inside r (by omega : i ≤ 44)).2)).run
  reads _ _ _ _ _ := rfl
  rule i on u au ub z out := by
    have w := j.physical (atTime j.h u) (pointAt j x k r i) z out
    have live := (q.life _ (Nat.lt_of_succ_lt (q.inside r (by omega : i ≤ 44)).2)).live u ⟨au,ub⟩
    refine ⟨_,(full_pulse w live).trans (congrArg _ (exposed_other _ _ ?_))⟩
    exact fun d p => p.2 (q.view_sides r on ⟨au,ub⟩ d).1
  onlyTip i on u l h := by
    cases i with
    | zero => exact (q.seed r ⟨l,h⟩).1
    | succ i => exact fun d test => False.elim ((q.view_sides r on ⟨l,h⟩ d).2 (by omega) test)
  donor i on u l h d hit := by
    rcases show d=(!r) ∨ d=r by cases r <;> cases d <;> decide with e|e
    · subst d
      exact ⟨i+1,le_rfl,(q.rear r on.le ⟨l,h⟩).2⟩
    subst d
    cases i with
    | zero =>
      have bad := (q.seed r ⟨l,h⟩).2
      exact False.elim (bad.2 (link_facts _ _ _ hit.1.2).1)
    | succ i => exact ⟨i,by omega,(q.fore r (by omega) ⟨l,h⟩).2⟩

/-- The discrepancy and every intervening link meet the
propagation hypotheses at all actual observation times. -/
theorem measured_front (q : Duel j x k a b) (r : Bool) :
    Seventeen.Front (q.measured r) 20 := by
  refine ⟨by change 20+1+delta ≤ 42; decide,by decide,
    fun u l h => (q.seed r ⟨l,h⟩).2,?_⟩
  exact fun n l u au ub =>
    ⟨(q.fore r (by omega : n ≤ 42) ⟨au,ub⟩).1,(q.fore r (by omega : n ≤ 42) ⟨au,ub⟩).2,
      fun d => (q.view_sides r (by omega : n+1 ≤ 42) ⟨au,ub⟩ d).2 (by omega)⟩

end Duel
end Chain
end Stage

end
end Gacs.Paper.Frontier
