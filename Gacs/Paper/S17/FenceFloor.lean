module

public import Gacs.Paper.S17.FenceAlarm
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

/-! §17.2. Every newly appearing exterior base is either the old occupied pitch or overlaps its body. -/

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
variable {e : j.RecoveryWindow} {r : Rims j.s}

/-- The 45-body reserve is taken entirely from ordinary
members, so this particular calculation needs an interior cut. -/
theorem near_inside (left : 45 ≤ r.L) (right : r.R+45 ≤ j.s.Q)
    (loc : Seventeen.around j.A (e.opening r) 45 x) :
    x ∈ Set.Ico e.y (e.y+(j.s.Q:ℤ)*j.M.B) := by
  obtain ⟨y,⟨a,b⟩,d⟩ := loc
  have lo : 45*(j.M.B:ℤ) ≤ (r.L:ℤ)*j.M.B :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast left) (by positivity)
  have hi : ((r.R:ℤ)+45)*j.M.B ≤ (j.s.Q:ℤ)*j.M.B :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast right) (by positivity)
  rw [add_mul] at hi
  change e.y+(r.L:ℤ)*j.M.B ≤ y at a
  change y < e.y+(r.R:ℤ)*j.M.B at b
  change |x-y| ≤ (↑(45:ℕ):ℤ)*j.M.B at d
  rw [abs_le] at d
  rw [Set.mem_Ico]
  omega

/-- Select the particular regular pitch covered by the
disputed seat. An exterior seat cannot select the opening. -/
theorem align_floor (body : x ∈ Set.Ico e.y (e.y+(j.s.Q:ℤ)*j.M.B))
    (away : x ∉ e.opening r) :
    ∃ k < j.s.Q, (k < r.L ∨ r.R ≤ k) ∧
      Nineteen.place j.s e.y k ≤ x ∧ x < Nineteen.place j.s e.y k+j.M.B := by
  let w := (j.M.B:ℤ)
  have pos : 0 < w := by unfold w; exact_mod_cast j.M.width
  let d := (x-e.y) / w
  have lt := Int.emod_lt_of_pos (x-e.y) pos
  have non := Int.emod_nonneg (x-e.y) pos.ne'
  have split : (x-e.y)%w + d*w = x-e.y := by
    rw [mul_comm]
    exact Int.emod_add_mul_ediv _ _
  rw [Set.mem_Ico] at body
  have now : 0 ≤ d := Int.ediv_nonneg (by omega) pos.le
  have last : d < (j.s.Q:ℤ) := lt_of_mul_lt_mul_right
    (show d*w < (j.s.Q:ℤ)*w by change e.y ≤ x ∧ x < e.y+(j.s.Q:ℤ)*w at body; omega) pos.le
  refine ⟨d.toNat,by omega,?_,?_⟩
  · by_contra! h
    have low : (r.L:ℤ)*w ≤ d*w := mul_le_mul_of_nonneg_right (by omega) pos.le
    have high : (d+1)*w ≤ (r.R:ℤ)*w := mul_le_mul_of_nonneg_right (by omega) pos.le
    rw [add_one_mul] at high
    apply away
    change e.y+(r.L:ℤ)*w ≤ x ∧ x < e.y+(r.R:ℤ)*w
    omega
  change e.y+(d.toNat:ℤ)*w ≤ x ∧ x < e.y+(d.toNat:ℤ)*w+w
  rw [Int.toNat_of_nonneg now]
  omega
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
