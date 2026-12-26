module

public import Gacs.Paper.S17.Relight.SpreadGoal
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

/-! §17.2. Preserve and propagate an absolute address, even across a modular cut. -/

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
variable {e : j.RecoveryWindow}



namespace Spread
variable {u w z : Time} {dir : Bool} {n : ℕ}


structure StripOn (j : Stage p d) (x : ℤ) (a b : Time) : Prop where
  safe : j.watchedRow x a b
  stay : keep j x a b
  age : ∀ k < j.s.Q, Seventeen.young j.A (Seventeen.baseAt j.A x k) a b

/-- The reached addresses alone give actual runs. -/
theorem StripOn.run (h : StripOn j x a b) (on : k < j.s.Q)
    (date : u ∈ Set.Icc a b) (seed : here j x k u) :
    MemberRun j.A (Seventeen.baseAt j.A x k) u b :=
  ⟨j.ground,date.2,h.stay k on u date seed,
    fun y c => h.safe.checks k on y ⟨date.1.trans c.1,c.2⟩⟩

/-- Finish cannot change a reached address. -/
theorem StripOn.stable (h : StripOn j x a b) (f : funded j.s) (on : k < j.s.Q)
    (date : u ∈ Set.Icc a b) (seed : here j x k u) (later : t ∈ Set.Icc u b) :
    here j x k t := by
  have path := h.run on date seed
  refine ⟨path.live t later,?_⟩
  change (j.markAt (Seventeen.baseAt j.A x k) t).addr.val = _
  rw [j.stored f path later.1 later.2]
  exact seed.2

/-- A correctly addressed member can use either interior side. -/
theorem here.facing (seed : here j x k t) (on : k < j.s.Q)
    (inside : if dir then k+1 < j.s.Q else 0 < k) :
    ¬endCell dir (j.A.F (j.A.h (Seventeen.baseAt j.A x k) t)).toHead := by
  unfold endCell Twelve.index
  change (Seventeen.row j.A x t k).addr.val % (j.s.Q:ℤ) ≠ _
  rw [seed.2,Int.emod_eq_of_lt (by omega) (by omega)]
  change (k:ℤ) ≠ endAddr j.s dir
  cases dir <;> simp only [endAddr,Bool.false_eq_true,ite_false,ite_true] at inside ⊢ <;> omega

/-- The real address of a member sibling is fixed by the known
side of the link, including splitWork. No global indexing is used. -/
theorem here.transmit (seed : here j x k t) (other : member j.A (Seventeen.baseAt j.A x m) t)
    (touch : siblings (Seventeen.row j.A x t k) (Seventeen.row j.A x t m) dir)
    (step : (m:ℤ) = (k:ℤ) + sign dir) : here j x m t := by
  refine ⟨other,?_⟩
  rcases touch.2.2.1 with same|cut
  · exact same.2.1.trans (by rw [seed.2,step])
  have one : 0 ≤ (Seventeen.row j.A x t k).addr.val ∧
      (Seventeen.row j.A x t k).addr.val < ((atLevel p.base j.n).Q : ℤ) := (j.registered seed.1).2
  have two : 0 ≤ (Seventeen.row j.A x t m).addr.val ∧
      (Seventeen.row j.A x t m).addr.val < ((atLevel p.base j.n).Q : ℤ) := (j.registered other).2
  have h := cut.address
  unfold Twelve.index at h
  rw [Int.emod_eq_of_lt two.1 two.2,Int.emod_eq_of_lt one.1 one.2] at h
  exact h.trans (by rw [seed.2,step])

end Spread
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
