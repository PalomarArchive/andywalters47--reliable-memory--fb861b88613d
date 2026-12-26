module

public import Bind22.PaceFastA
public import Mine.TracesDoom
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

/-! The first late loss in an opening that reaches an end, with neither `dry` nor `tip`. The count of depth stops at the
end cell, so an arm beyond the end does not hold a stub (`Fixed.open_room_w`). -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.Support
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {r : Rims j.s} {a b u w z : Time} {k n : ℕ} {side : Bool}

/-- A member away from the centre that is lost was open on one side within the row at its last read. -/
theorem Fixed.loss_side (h : Fixed j x r a b) (f : funded j.s) (on : k < j.s.Q) (off : ¬Control.midway j.s (k:ℤ))
    (live : member j.A (Seventeen.baseAt j.A x k) b)
    (act : PhysicalRead j.A (Seventeen.baseAt j.A x k) b w)
    (lost : ¬member j.A (Seventeen.baseAt j.A x k) w) :
    ∃ side, onward j.s k side ∧ ¬j.contact (Seventeen.baseAt j.A x k) side b := by
  have here : b ∈ Set.Icc a b := ⟨h.order,le_rfl⟩
  have m : (j.readControl (Seventeen.baseAt j.A x k) b).center.2.kind = .member := live
  rcases departure (j.physical (atTime j.h b) _ _ act.called) m lost with fin|⟨_,_,why⟩
  · have site : Control.midway j.s (j.A.F (j.A.h (Seventeen.baseAt j.A x k) b)).addr.val := fin.1.near m fin.2
    have eq : (j.A.F (j.A.h (Seventeen.baseAt j.A x k) b)).addr.val = (k:ℤ) := h.stay.aligned k on b h.order le_rfl live
    rw [eq] at site
    exact (off site).elim
  obtain ⟨side,way,cut,-⟩ := h.brim_charge_w f on (h.run on here live) here why
  exact ⟨side,way,cut⟩

/-- Late in a constant stretch a member is lost only with its mark timer nearly run out. An arm beyond the end makes no
difference. -/
theorem Fixed.worn_loss (h : Fixed j x r a b) (f : funded j.s) (on : k < j.s.Q)
    (dry : ∀ v ∈ Set.Icc a b, frayed j x k v →
      ¬((j.fields.repair (j.h (Seventeen.baseAt j.A x k) v)).doomed = true ∧
      j.s.U-2*j.s.Q < (j.fields.repair (j.h (Seventeen.baseAt j.A x k) v)).age.val))
    (early : a+516*j.s.high ≤ u) (eq : u+267*j.s.high = b)
    (live : member j.A (Seventeen.baseAt j.A x k) b)
    (act : PhysicalRead j.A (Seventeen.baseAt j.A x k) b w)
    (lost : ¬member j.A (Seventeen.baseAt j.A x k) w) :
    (j.fields.delay (j.h (Seventeen.baseAt j.A x k) (u+j.s.high))).val < 100000 := by
  obtain ⟨side,off,open',why⟩ := h.side_loss f on dry early eq live act lost
  rcases why with timer|tip
  · exact timer
  have room := h.open_room_w f on (side:=side) (by cases side <;> simpa [onward] using off)
    (h.run on ⟨h.order,le_rfl⟩ live) open' (by
      refine le_trans ?_ (early.trans (eq ▸ le_self_add))
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _) le_rfl
  have := room.2.2
  cases side <;> simp at this tip <;> omega
end
end Gacs.Paper.Frontier.Stage.Support
