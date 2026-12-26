module

public import Gacs.Paper.S17.ScarSides
public import Gacs.Paper.S17.Skim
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

/-! §17.2(1). Charge the Purge survey directly to a single impact in the centered clock test. -/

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
variable {e : j.RecoveryWindow}

/-- The 46-dwell active test needs only the lower body and its
two actual outside ports. The guard for the impact pays for all
of them, including old held reads. -/
def scanner (q : e.Urgent i v a b) (f : funded j.s) {l r : ℤ}
    (lo : e.y ≤ l) (hi : r ≤ e.y+(j.s.Q:ℤ)*j.M.B)
    (small : r ≤ l+(delta:ℤ)*j.M.B) :
    Scan j.fields (Set.Ico l r) (v+20*j.s.high) (v+60000000*j.s.high) := by
  have area := e.healing_area q.hit q.room
  have ready : 2*j.A.M.P.upper ≤ v+20*j.s.high :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 20) zero_le) le_add_self
  refine ⟨⟨⟨j.ground,?_,?_⟩,?_⟩,j.protocol f,actualStrict j,j.orders,rfl,
    (limits j.s).2.2.2.2,(show 100000 ≤ 100000000000 by decide).trans q.core.size⟩
  · rintro y ⟨r₀,r₁⟩ z ⟨u₀,u₁⟩
    change |y-z| < (delta:ℤ)*j.M.B
    rw [abs_lt]
    omega
  · rintro y ⟨r₀,r₁⟩ t late stop
    apply area.testedAt ready _ (late.trans_lt (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))) stop
    rw [Set.mem_Icc,add_mul]
    omega
  · rintro y ⟨r₀,r₁⟩
    have lag : 3*j.A.M.P.upper ≤ 46*j.A.M.P.upper := by gcongr; norm_num
    refine ⟨lag.trans le_add_self,?_⟩
    intro z touch t prev stop
    have warm : v+20*j.s.high < t := lt_of_add_lt_add_right
      ((add_le_add_right lag _).trans_lt prev)
    apply area.testedAt ready _ (warm.trans_le le_self_add) stop
    rw [Set.mem_Icc,add_mul]
    rcases touch with rfl | ⟨s,rfl⟩
    · omega
    unfold Gap15.near Ten.shift
    rw [show j.A.M.B = j.M.B by rfl]
    cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
