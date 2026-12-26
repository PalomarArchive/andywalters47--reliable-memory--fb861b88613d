module

public import Gacs.Paper.S17.FinalFore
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

/-! §17.2. The local minimum update is enabled by the actual service reads. -/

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

/-- No abstract fairness or precomputed clock action is needed
at a strict minimum on either surviving arm. -/
theorem minimum_acts (r : Bool) (le : n < 20)
    (late : a+2772*j.s.high ≤ t) (stop : t ≤ b)
    (ready : Seventeen.fits (up j x k a r t) n) :
    moves (signal j x k r n t) (j.readControl (pointAt j x k r n) t).center.2.depth := by
  have h : t ∈ Set.Icc a b := ⟨le_self_add.trans late,stop⟩
  have mr := q.marked_at r le.le late stop
  have ms := q.marked_at r (n:=n+1) le late stop
  obtain ⟨front,z,l⟩ := q.fore_ready r le late stop ready
  have lag : a+4*j.s.high ≤ t :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans late
  refine ⟨r,mr.1,?_,q.back_depth r (by omega) lag stop,?_,?_,?_,z,l⟩
  · rw [(q.rear r (by omega : n ≤ 42) h).2]
    exact ms.1
  · intro w
    refine ⟨(q.view_sides r (by omega : n ≤ 42) h w).1,?_⟩
    rcases show w = r ∨ w = (!r) by cases w <;> cases r <;> decide with e|e
    · rw [e]; exact front
    · rw [e]; exact q.paired_back r (by omega) h
  · rw [(q.rear r (by omega : n ≤ 42) h).2]
    refine ⟨?_,ms.2.trans mr.2.symm⟩
    change (signal j x k r (n+1) t).center.frozen.val ≠ 0
    have p := ms.1
    unfold points at p
    split at p <;> omega
  · rw [mr.2]
    have slope := q.incline r h n le
    rw [(q.pitch r (by omega : n ≤ 41) h).2]
    change up j x k a r t (n+1) - up j x k a r t n = 1
    have := ready.1
    omega
end Duel
end Chain
end Stage

end
end Gacs.Paper.Frontier
