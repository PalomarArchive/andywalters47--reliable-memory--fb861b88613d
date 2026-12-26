module

public import Gacs.Paper.S17.RidgeDeparture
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

/-! §17.2. A protected pitch cannot reach the terminal cut from an established age. -/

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

/-- Any starting age above one repair budget remains away
from the terminal cut on its entire continuous member run.
Every Heal-sync, March and pending command is charged. -/
theorem ridge_age (on : k < j.s.Q) (ok : ¬e.scar k)
    (run : MemberRun j.A (Nineteen.place j.s e.y k) b t)
    (short : t ≤ b+100000*j.s.high)
    (lo : 150002 ≤ (stateRow j.r j.h e.y b k).age.on) :
    (stateRow j.r j.h e.y t k).age.on < j.s.U-1 := by
  let y := Nineteen.place j.s e.y k
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite y y run.first
  have ticks := short_grid g run (limits j.s).2.2.2.2 short
  let age (i : ℕ) := (j.A.F (j.h y (g.date i))).age
  have ab := (q.live on ok).first
  have hi : (age 0).on + 5*j.s.Q < j.s.U := by
    simp only [age,g.first]
    exact q.initial_age ⟨ab,le_rfl⟩ on
  have large := q.core.size
  have up (i : ℕ) (l : i ≤ g.n) : 150002 ≤ (age i).on+i ∧ (age i).on ≤ (age 0).on+i := by
    induction i with
    | zero =>
      rw [Nat.add_zero]
      simp only [age,g.first]
      exact ⟨lo,le_rfl⟩
    | succ i ih =>
      have prev := ih (Nat.le_of_succ_le l)
      have m : |offset (age i) (age (i+1))| ≤ 1 := j.pin_step run g l
      have low := on_upper (reverse_amount m)
      have high := on_upper m
      have h : (age i).on ≠ j.s.U-1 := by omega
      have z : (age i).on ≠ 0 := by omega
      exact ⟨by have := low.resolve_right (fun q => h q.2); omega,
        by have := high.resolve_right (fun q => z q.1); omega⟩
  have end' : (age g.n).on < j.s.U-1 := by have := up g.n le_rfl;omega
  simp only [age,g.last] at end'
  exact end'
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
