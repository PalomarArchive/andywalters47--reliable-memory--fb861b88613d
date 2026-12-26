module

public import Gacs.Paper.S17.ApertureCost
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

/-! §17.2. The last protected rear pitch excludes a spurious cut at the donor. -/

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

variable {r : Rims j.s}

/-- If the donor is at the last age, every rear sibling remains
within one ordinary step of the cut in either sense. -/
theorem through_rear (seq : ℕ → Age j.s)
    (edges : ∀ n < k, |offset (seq n) (seq (n+1))| ≤ 1)
    (last : (seq 0).on = j.s.U-1) :
    (seq k).on ≤ k ∨ j.s.U-1 ≤ (seq k).on+k := by
  induction k with
  | zero => exact .inr (by omega)
  | succ k ih =>
    have d := edges k (by omega)
    have h := on_upper d
    have r := on_upper (reverse_amount d)
    have := ih fun n g => edges n (by omega)
    omega

/-- The rear path has reached the old lip after exactly as many
steps as this service turn's index, for either orientation. -/
theorem rear_lip (left : 0 < r.L) (right : r.R < j.s.Q) (at' : k < r.length) :
    RecoveryWindow.lip (j:=j) r (r.behind k k) := by
  have lt := r.le
  unfold Rims.length at at'
  unfold RecoveryWindow.lip RecoveryWindow.flank Rims.behind Rims.addr
  split <;> omega

/-- The old lip supplies both clock bounds. In particular the
one-period exception at a missing forward neighbor is impossible. -/
theorem rear_bound (left : 0 < r.L) (right : r.R < j.s.Q) (at' : k < r.length)
    (rear : ∀ n < delta, rearRow j.A x r k n t)
    (young : (stateRow j.r j.h x t (r.behind k k)).age.on + delta < j.s.U-1)
    (paid : delta < (stateRow j.r j.h x t (r.behind k k)).age.on) :
    (atCell j.A ⟨r.point j.A x k,t⟩).age.on ≠ j.s.U-1 := by
  let seq n : Age j.s := (stateRow j.r j.h x t (r.behind k n)).age
  have len := r.middle left right
  have h : k < delta := at'.trans_le len
  have edges (n) (l : n < k) : |offset (seq n) (seq (n+1))| ≤ 1 := by
    obtain ⟨_,_,actual,sib⟩ := rear n (l.trans h)
    unfold Gap15.neighborsAt at sib
    rw [actual] at sib
    exact sibling_offset sib
  have start : r.behind k 0 = r.addr k := by simp [Rims.behind]
  intro bad
  have eq : (seq 0).on = j.s.U-1 := by
    dsimp only [seq]
    rw [start]
    exact bad
  have w := through_rear (j:=j) seq edges eq
  dsimp only [seq] at w
  omega
end Stage

end
end Gacs.Paper.Frontier
