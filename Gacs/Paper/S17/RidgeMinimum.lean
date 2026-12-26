module

public import Gacs.Paper.S17.RidgeReturnCost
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

/-! §17.2. A third unit of starting reserve excludes a zero-age representation on the dangerous lifetime. -/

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
namespace RecoveryWindow.Urgent
variable {e : j.RecoveryWindow} (q : e.Urgent i v a b) {r : Rims j.s}
include q


/-- In the rising-age branch the old lip cannot be at zero when a
newly arrived neighbor breaks away. The previous nonterminal bound
at each prefix prevents a rollover. -/
theorem above_zero (on : k < j.s.Q) (ok : ¬e.scar k)
    (run : MemberRun j.A (Nineteen.place j.s e.y k) b t)
    (short : t ≤ b+100000*j.s.high)
    (lo : 150003 ≤ (stateRow j.r j.h e.y b k).age.on) :
    0 < (stateRow j.r j.h e.y t k).age.on := by
  let y := Nineteen.place j.s e.y k
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite y y run.first
  have ticks := short_grid g run (limits j.s).2.2.2.2 short
  let age (i : ℕ) := (j.A.F (j.h y (g.date i))).age
  have prev (n : ℕ) (l : n ≤ g.n) : 150003 ≤ (age n).on+n := by
    induction n with
    | zero =>
      rw [Nat.add_zero]
      simp only [age,g.first]
      exact lo
    | succ n ih =>
      have step := g.point (i:=n) (Nat.le_of_succ_le l)
      have ok₀ : (age n).on < j.s.U-1 :=
        q.ridge_age on ok (run.until step.1 step.2.1) (step.2.1.trans short) (by omega)
      have m : |offset (age n) (age (n+1))| ≤ 1 := j.pin_step run g l
      have back := (on_upper (reverse_amount m)).resolve_right (fun p => ok₀.ne p.2)
      have := ih (Nat.le_of_succ_le l)
      omega
  have positive : 0 < (age g.n).on := by have := prev g.n le_rfl; omega
  simp only [age,g.last] at positive
  exact positive

end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
