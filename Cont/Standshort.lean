module

public import Cont.Fates

/-! **A captured row stands for one lower period, whatever comes later.** As `stands_on`, but the clean band ends at the date asked for,
so a lower hit after that date does no harm. With it `Clean.fate` needs a clean strip only up to the last date used. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open Gacs.Paper.Frontier.Stage.Pending Gacs.Paper.Frontier.Stage.Ballot Gacs.Paper.Frontier.WorkBand Gacs.Paper.Frontier.WorkBand.Cycle
open scoped Classical ENNReal
noncomputable section

section any
variable {p : Design} {d : ℝ} {j : Stage p d} {z : ℤ} {c t : Time}

/-- A settled low row is a whole row up to any date less than one lower period later. -/
theorem strip_upto (room : Lift21.wideEnough ≤ j.s.plan.R) (start : 3*j.s.high ≤ c) (low : Nineteen.settled j.r j.h z c)
    (clear : j.clearBand z (leadIn j.s c) t) (ct : c ≤ t) (tc : t < c+j.s.next.low) : j.RimStrip z (seedAt j.s c) t (j.s.Q/2) := by
  have big := room_of_width _ room
  have st : seedAt j.s c+2*j.s.high = c := seed_date start
  have before : seedAt j.s c ≤ c := le_self_add.trans st.le
  have rim := rim_of_clear start low (before.trans ct) clear
  have width := (stages j.s).1
  refine ⟨Gap15.affordable big,⟨by omega,by omega⟩,rim.1,rim.2,
    fun v hit early => (low v (early.le.trans st.le) (st.ge.trans (add_le_add_left hit.1 _))).1,fun v hv => ?_⟩
  by_contra no
  obtain ⟨hi,_,_,_,h1,h2⟩ := stretch_clear (j := j) room start low (clearBand_mono clear le_rfl hv.2.le) ⟨v,⟨hv.1,le_rfl⟩,no⟩
  exact (h2.trans (h1.trans hv.2.le)).not_gt tc
end any

variable (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {z : ℤ} {lo c t : Time} {a N : ℕ}

end
end Gacs.Paper.SteadyBirth
