module

public import Bind22.WallMid
public import Bind22.AgeCloseA
public import Bind22.AgeSeedB
public import Bind22.Tense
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

/-! No own member of a band at an end of the row is under an order to retire: only the centre is. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {k : ℕ} {g t v w T : Time} {e : j.RecoveryWindow} {r : Rims j.s}

/-- An own member away from the centre is not under an order to retire. -/
theorem own_free (off : ¬Control.midway j.s (k:ℤ)) (own : e.Own_w k t) : ¬e.centreOrder k t := by
  intro order
  have site := order.near
  obtain ⟨m,ix⟩ := own_iff_w.mp own
  have pl := member_place (legal_spot j (Seventeen.baseAt j.A e.y k) t) m
  have same : (j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) t)).addr.val =
      (spot j (Seventeen.baseAt j.A e.y k) t).addr.val :=
    congrArg (fun c => c.addr.val) (j.fields.actor (j.h (Seventeen.baseAt j.A e.y k) t))
  have ix' : (spot j (Seventeen.baseAt j.A e.y k) t).addr.val % (j.s.Q:ℤ) = k := ix
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at ix'
  rw [same,ix'] at site
  exact off site

/-- A band at most 42 wide at an end of the row does not contain the centre. -/
theorem off_centre (edge : r.L = 0 ∨ r.R = j.s.Q) (size : r.R ≤ r.L+42) (lk : r.L ≤ k) (kr : k < r.R) :
    ¬Control.midway j.s (k:ℤ) := by
  have := (stages j.s).1
  unfold Control.midway center
  omega

/-- `old` for a band at an end of the row. -/
theorem old_free (clean : j.Swept e.y r (eve_w j v) T) (gd : dawn j v+j.s.high ≤ g)
    (edge : r.L = 0 ∨ r.R = j.s.Q) (size : r.R ≤ r.L+42) (lk : r.L ≤ k) (kr : k < r.R) (gw : g < w) (wT : w ≤ T)
    (org : e.original v k w) (act : PhysicalRead j.A (Seventeen.baseAt j.A e.y k) t w) : ¬e.centreOrder k t := by
  have on := kr.trans_le r.inside
  have dt : dawn j v ≤ t := (lt_of_add_lt_add_right (gd.trans_lt (gw.trans act.short))).le
  exact own_free (off_centre edge size lk kr) (swept_native_w clean ((eve_dawn_w j v).trans dt)
    (act.before.le.trans wT) lk kr on (org.2.2.2 t ⟨dt,act.before⟩))
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
