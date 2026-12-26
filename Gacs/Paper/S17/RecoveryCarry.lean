module

public import Gacs.Paper.S17.RecoveryCall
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

/-! §17.2 → §20.2. Recovery may be earlier than the clear suffix chosen by the long clock. Carry the two full dwells to a commonOn date using the surviving age reserve and the actual post-impact tests. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Gap15
variable {p : Design} {δ : ℝ} {j : Stage p δ} {x : ℤ} {i m k : ℕ} {a b t v u w : Time}

namespace RecoveryWindow
variable (e : j.RecoveryWindow) {r z : Time}

theorem advance_lit (f : funded j.s) (c : Core j.s i) (hit : e.impact r)
    (old : z ≤ e.u) (near : r ≤ b+42*j.s.high)
    (room : b+62000000*j.s.high ≤ e.v)
    (young : ∀ v ∈ Set.Icc z (b+62000000*j.s.high), j.beforeEndOn e.y i v)
    (light : e.lit r) (still : Shift.back = 0 := by rfl) :
    j.warmRowOn e.y (b+61000000*j.s.high) e.v := by
  obtain ⟨s,start,stop,burn,_⟩ := light
  have start := (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num : (20:Time) ≤ 200) zero_le) r).trans start
  have begun : z ≤ s := old.trans (hit.1.le.trans (le_self_add.trans start))
  have enough : s ≤ b+61000000*j.s.high := by
    apply (le_self_add.trans stop).trans
    apply (add_le_add_left near _).trans
    rw [add_assoc,← add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have lit : j.warmRowOn e.y s (b+62000000*j.s.high) :=
    fun t q low => (burn t ⟨q.1,low⟩).still still
  have test := e.after_impact hit start room
  intro y lock low
  change y < b+61000000*j.s.high+2*j.s.high at low
  have finish : y ≤ b+62000000*j.s.high := by
    rw [add_assoc,←add_mul] at low
    exact low.le.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  exact j.whole_untilOn f c.inner lit test
    (fun _ p => (young _ ⟨begun.trans p.1,p.2.le⟩).below)
    ⟨enough.trans lock.1,finish⟩

end RecoveryWindow

end Stage

end
end Gacs.Paper.Frontier
