module

public import Gacs.Paper.S17.PatchStart
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! §16.4. A clean interior segment through the entire healing allowance. -/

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

/-- Six hundredths of a billion upper dwells plus the approach
fit half a billion paid read steps under the printed rate ratio. -/
theorem shield_time (j : Stage p d) :
    60000020*j.s.high ≤ ((500000000:ℕ):Time)*(j.M.P.lower/4) := by
  have rate : 2*j.s.high ≤ 3*j.M.P.lower := (limits j.s).2.2.2.2
  calc
    _ = 30000010*(2*j.s.high) := by ring
    _ ≤ 30000010*(3*j.M.P.lower) :=
      mul_le_mul_of_nonneg_left rate zero_le
    _ = 90000030*j.M.P.lower := by ring
    _ ≤ 125000000*j.M.P.lower :=
      mul_le_mul_of_nonneg_right (by norm_num) zero_le
    _ = _ := by push_cast; ring

namespace RecoveryWindow
variable {e : j.RecoveryWindow}

/-- During the injury and the healing interval all ages in a
protected interior strip remain coherently linked. Its inner
43 sites give the clock, with room to spare for local recovery. -/
theorem Landing.survives {u : Time}
    (q : e.Landing i v a b) (f : funded j.s) (c : Core j.s i)
    (origin : u+2*j.s.high = e.u)
    (shield : j.cleanStrip e.y i 1000000000 u e.v)
    (date : t ∈ Set.Icc b e.v) (soon : t ≤ v+60000000*j.s.high)
    (early : ∀ w ∈ Set.Ico e.u t, j.belowAtOn e.y i w) :
    ∀ w ∈ Set.Icc a t, j.StripOn e.y i 100000000 w ∧
      (stateRow j.r j.h e.y w i).age.on < j.s.U-1 := by
  have ua : u ≤ a := le_of_add_le_add_right
    (origin.le.trans (q.starts.trans q.near.ge))
  have before (w : Time) (g : w ∈ Set.Ico a t) : j.belowAtOn e.y i w := by
    rcases le_total w b with h|h
    · exact (q.base w ⟨g.1,h⟩).2
    exact early w ⟨q.starts.trans h,g.2⟩
  have bound : t ≤ b+((500000000:ℕ):Time)*(j.M.P.lower/4) := by
    have q' := soon.trans (add_le_add_left q.room (60000000*j.s.high))
    rw [add_assoc,←add_mul,show (20:Time)+60000000 = 60000020 by norm_num] at q'
    exact q'.trans (add_le_add_right (shield_time j) _)
  have sub : 100000000+500000000 ≤ 1000000000 := by decide
  exact strip_cone f (c.space.smaller sub) q.near.le q.base before
    (shield.sub sub ua date.2) date.1 bound

end RecoveryWindow

end Stage

end
end Gacs.Paper.Frontier
