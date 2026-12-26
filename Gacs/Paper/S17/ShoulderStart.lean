module

public import Gacs.Paper.S17.ShoulderFlag
public import Finish.RowOn
public import Finish.On.ShoulderLife
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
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
public import Finish.Opening

/-! §17.2. Recover the protected pre-impact prefix directly from the chosen capture and clock. -/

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

/-- The three old fields needed before the first direct damage. -/
def standby (j : Stage p d) (x : ℤ) (k : ℕ) (t : Time) :=
    let y := Nineteen.place j.s x k
    (j.fields.repair (j.h y t)).healing.val = 0 ∧
      (j.fields.repair (j.h y t)).decaying = false ∧ j.fields.delay (j.h y t) = loaded markDelay

namespace RecoveryWindow
variable (e : j.RecoveryWindow)

/-- Before a late incident the actual prefix is available in
the recovery problem. It starts two upper dwells before the
capture, so even the first row need not be postulated. -/
def previous (b : Time) := ∃ z, z+2*j.s.high = e.u ∧ j.SolidOn e.y z b

theorem pre_hit (f : funded j.s) (c : Core j.s i)
    (first : e.Opening) (hit : e.impact v)
    (q : e.Landing i v a b) (stop : b ≤ e.v)
    (prior : ∀ w ∈ Set.Ico e.u b, j.belowAtOn e.y i w) (late : e.u < b) :
    e.previous b := by
  obtain ⟨z,h⟩ := e.window_start first
  have lead := q.choice.resolve_left late.ne'
  have safe := e.prior_impact hit h.ge stop lead.le
  exact ⟨z,h,le_self_add.trans (h.le.trans q.starts),safe,
    fun _ w => j.whole_untilOn f c.inner (e.first_warm first h) safe
      (e.first_below c first h prior) w⟩

/-- If the strike comes late enough, every sufficiently inset pitch
is fully reset on both dwells before the chosen landing.
No duty is assigned to a support crossing either end of the row. -/
theorem pre_reset (q : e.Landing i v a b)
    (prefixRow : e.u < b → e.previous b)
    (late : e.u+800000000020*j.s.high ≤ v) (on : recessed j.s 44 k)
    (good : t ∈ Set.Icc a b) : j.standby e.y k t := by
  have wait₀ : e.u+800000000000*j.s.high ≤ b := by
    apply le_of_add_le_add_right (a:=20*j.s.high)
    rw [add_assoc,←add_mul,show (800000000000:Time)+20=800000000020 by norm_num]
    exact late.trans q.room
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  obtain ⟨z,h,run⟩ := prefixRow
    ((lt_add_of_pos_right _ (mul_pos (by norm_num) pos)).trans_le wait₀)
  apply run.reset on _ good.2
  apply le_of_add_le_add_right (a:=2*j.s.high)
  rw [add_right_comm,h]
  exact wait₀.trans (q.near.ge.trans (add_le_add_left good.1 _))
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
