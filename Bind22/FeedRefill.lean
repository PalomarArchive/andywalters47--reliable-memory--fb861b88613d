module

public import Bind22.Worn
public import Middle22.Refill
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

/-! A refill is not lost worn. Its mark timer starts full and loses at most one per call, so it is at least 100000
for 3,090,000 dwells after the birth, whatever the member reads (`delay_left55`). A worn loss has a timer below 100000
at its mark date, so the lost member has been there since before dawn. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {r : Rims j.s} {i k : ℕ}
  {a b c g s t v w z : Time}

/-- The timer of a refill at any date of its life, the last read and the wait for the loss included. -/
theorem Refill.timer_left (h : e.Refill v k a t w) (az : a ≤ z) (zw : z < w)
    (short : z ≤ a+((3090000:ℕ):Time)*j.s.high) :
    100000 ≤ (j.fields.delay (j.h (Seventeen.baseAt j.A e.y k) z)).val := by
  rcases le_or_gt z t with zt|tz
  · exact delay_left55 (h.run.until az zt) short h.timer
  have same : j.h (Seventeen.baseAt j.A e.y k) z = j.h (Seventeen.baseAt j.A e.y k) t := h.act.held z tz.le zw
  rw [same]
  exact delay_left55 h.run (tz.le.trans short) h.timer

/-- A worn loss within 3,090,000 dwells of the birth is not the loss of a refill. -/
theorem Worn.not_refill {b' : Time} (h : e.Worn r s g c b' w k) (x : e.Refill v k a t w)
    (short : g ≤ a+((3090000:ℕ):Time)*j.s.high) : False := by
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have on : k < j.s.Q := h.hi.trans_le r.inside
  have run := h.fixed.run on ⟨h.fixed.order,le_rfl⟩ h.live
  have cg : c+1134*j.s.high = g := by
    have e₀ : c+1134*j.s.high+266*j.s.high = g+266*j.s.high := by rw [h.mark,←h.long]; ring
    exact add_right_cancel e₀
  have gb : g ≤ b' := by rw [←h.mark]; exact le_self_add
  have seen {y : Time} (m : member j.A (Seventeen.baseAt j.A e.y k) y) :
      seenLetter j.M.L (j.A.h (Seventeen.baseAt j.A e.y k) y) :=
    j.ground.letters _ (by rw [show (j.A.F (j.A.h (Seventeen.baseAt j.A e.y k) y)).kind = .member from m]; trivial)
  have two : j.s.high < 2*j.s.high := by rw [two_mul]; exact lt_add_of_pos_right _ pos
  rcases le_or_gt a g with ag|ga
  · exact absurd (x.timer_left ag (gb.trans_lt h.read) short) (not_le.mpr h.spent)
  by_cases ab : a ≤ b'
  · refine x.fresh.dim (max g (a-j.s.high)) ?_ (max_lt ga (tsub_lt_self (bot_le.trans_lt ga) pos))
      (seen (run.live _ ⟨(le_self_add.trans cg.le).trans (le_max_left _ _),max_le gb (tsub_le_self.trans ab)⟩))
    calc a ≤ a-j.s.high+j.s.high := le_tsub_add
      _ ≤ max g (a-j.s.high)+j.s.high := add_le_add_left (le_max_right _ _) _
      _ < max g (a-j.s.high)+2*j.s.high := add_lt_add_right two _
  push Not at ab
  exact x.fresh.dim b' ((x.run.first.trans_lt x.act.before).trans (h.short.trans (add_lt_add_right two _))) ab
    (seen h.live)

/-- A member lost worn with its mark date at most 3,090,000 dwells after dawn has been there since dawn. -/
theorem Urgent.worn_original {b' u₀ u₁ : Time} (q : e.Urgent i v u₀ u₁) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (hw : w ≤ v+60000000*j.s.high)
    (bad : e.falls k (dawn j v) w) (worn : e.Worn r s g c b' w k)
    (short : g ≤ dawn j v+((3090000:ℕ):Time)*j.s.high) : e.original v k w := by
  by_contra new
  obtain ⟨a,t,x⟩ := q.refill_of_fall f init big worn.hi hw bad new
  exact worn.not_refill x (short.trans (add_le_add_left x.after.le _))

end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
