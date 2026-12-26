module

public import Gacs.Paper.S17.FinalSigns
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

/-! §17.2. Use the occupied physical pitches for the directed pulse on either side. -/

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

/-- All tested shoulders lie strictly inside the covered row. -/
theorem inside (r : Bool) (short : n ≤ 44) :
    0 < tooth k r n ∧ tooth k r n+1 < j.s.Q := by
  have := q.R
  have := q.L
  cases r <;> simp [tooth] <;> omega

/-- No assumed alignment at the back of a pulse.
The actual pitches are adjacent and already siblings. -/
theorem arm (r : Bool) (short : n < 44) (when₀ : t ∈ Set.Icc a b) :
    Gap15.near j.A (pointAt j x k r n) (!r) = pointAt j x k r (n+1) ∧
    siblings (plate j x t (tooth k r n)) (plate j x t (tooth k r (n+1))) (!r) := by
  have := q.L
  have := q.R
  cases r
  · simp only [pointAt,tooth,Bool.false_eq_true,ite_false,Bool.not_false]
    rw [← Nat.add_assoc]
    exact ⟨forward_site _ _ _,q.paired t when₀ _ (by omega) (by omega)⟩
  · simp only [pointAt,tooth,ite_true,Bool.not_true]
    rw [show k-n=k-(n+1)+1 by omega]
    exact ⟨prior_site _ _ _,Thirteen.swap _ _ true (q.paired t when₀ _ (by omega) (by omega))⟩

/-- In the other direction the opposed tips are also visible
at their own lattice positions. -/
theorem face (r : Bool) (when₀ : t ∈ Set.Icc a b) :
    Gap15.near j.A (pointAt j x k r 0) r = pointAt j x k (!r) 0 ∧
    Matched (plate j x t (tooth k r 0)) (plate j x t (tooth k (!r) 0)) r ∧
    ¬siblings (plate j x t (tooth k r 0)) (plate j x t (tooth k (!r) 0)) r := by
  cases r <;> simp only [tooth,pointAt,Bool.not_false,Bool.not_true,ite_true,
    Bool.false_eq_true,ite_false,Nat.add_zero,Nat.sub_zero]
  · exact ⟨prior_site _ _ _,Seventeen.reversed (q.ready _ when₀),fun e =>
      q.apart _ when₀ (Thirteen.swap _ _ false e)⟩
  · exact ⟨forward_site _ _ _,q.ready _ when₀,q.apart _ when₀⟩
end Duel
end Chain
end Stage

end
end Gacs.Paper.Frontier
