module

public import Gacs.Paper.S17.FinalApply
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

/-! §17.2. Control delayed writes across an arbitrary interval of the two surviving shoulders. -/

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

/-- An actual observation in a correction arm cannot have
fallen, once the last stale write has cleared. -/
theorem grows (r : Bool) (le : n ≤ 20)
    (settled : a+2772*j.s.high+j.s.high ≤ u) (first : u ≤ t) (last : t ≤ b) :
    up j x k a r u n ≤ up j x k a r t n := by
  let y := pointAt j x k r n
  have on := Nat.lt_of_succ_lt (q.inside r (by omega : n ≤ 44)).2
  have start : a ≤ u := le_self_add.trans (le_self_add.trans settled)
  have run := (q.life _ on).during start first last
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite y y run.first
  have same (s w : Time) (eq : j.A.h y s = j.A.h y w) :
      up j x k a r s n = up j x k a r w n := by
    have h := congrArg (fun z => (j.A.F z).toCell) eq
    change plate j x s (tooth k r n) = plate j x w (tooth k r n) at h
    rw [up,up,h]
  have all (m : ℕ) (lim : m ≤ g.n) :
      up j x k a r u n ≤ up j x k a r (g.date m) n := by
    induction m with
    | zero => rw [g.first]
    | succ m ih =>
      refine (ih (Nat.le_of_succ_le lim)).trans ?_
      by_cases e : j.A.h y (g.date (m+1)) = j.A.h y (g.date m)
      · exact (same _ _ e).symm.le
      obtain ⟨w,hit,agree⟩ := PairGrid.active (A:=j.A) g run lim e
      have late : a+2772*j.s.high ≤ w := le_of_add_le_add_right
        (settled.trans ((g.point lim).1.trans hit.short.le))
      have p := q.produced r le late hit.before.le ((g.point lim).2.1.trans last) hit.called
      rw [←same _ _ agree]
      by_cases change : moves (signal j x k r n w)
          (j.readControl (pointAt j x k r n) w).center.2.depth ∧
          Control.permitted (j.readControl (pointAt j x k r n) w)
      · rw [p.1 change]
        omega
      · exact (p.2 change).symm.le
  have h := all g.n le_rfl
  rwa [g.last] at h
end Duel
end Chain
end Stage

end
end Gacs.Paper.Frontier

