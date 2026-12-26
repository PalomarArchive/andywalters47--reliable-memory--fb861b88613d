module

public import Gacs.Paper.Frontier.FloorSeen

/-! §§18–20. On an actual struck task the same dated receipts that
give atomicity also give an early physical tap for the next level.
The last statement requires a fast timestamp only for a selected
safe pair, never for the rejected ones. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot Stage.Pending Loading Loading.Post

variable (g : Goal) (j : Stage (Assembly.receiver.design g) g.val)

variable (e : j.Task)
theorem earlyEnough (clock : Clock j.r j.h j.c j.M) {t : Time} (atFirst : soon g j e t) :
    e.u < t ∧ t+j.s.next.low/4 ≤ e.v := by
  have fit : j.s.next.low/16+j.s.next.low/4 ≤ j.s.next.low := by
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith [NNReal.coe_nonneg j.s.next.low]
  refine ⟨atFirst.1,?_⟩
  calc
    _ ≤ e.u+j.s.next.low/16+j.s.next.low/4 := add_le_add_left atFirst.2 _
    _ ≤ e.u+j.s.next.low := by rw [add_assoc];exact add_le_add_right fit _
    _ ≤ e.v := clock.through _ _ _ _ e.openAt e.event rfl

theorem atReceipt (init : j.startBirth) (k : Evaluation j.r j.h e.x e.a e.v e.u)
    (log : Retrieve j.r j.h k)
    (chosen : ∀ i, agrees (L:=j.L) (log.messages i) →
      (∀ b, b < i → ¬agrees (L:=j.L) (log.messages b)) → soon g j e (log.messages i).time) :
    fast g j e := by
  obtain ⟨i,y,z⟩ := receives j.r j.h log
  have first := chosen i y z
  have time := log.early i
  have c : (log.messages i).time < e.v := by
    have pos := (limits j.s.next).2.2.1
    exact (lt_add_of_pos_right _ (by positivity : 0 < j.s.next.low/4)).trans_le time.2
  have same : decoded j.r j.h e.x (log.messages i).time = decoded j.r j.h e.x e.u := by
    by_contra ne
    obtain ⟨w,m,l,n⟩ := change_between (right_discrete (decoded_grid j.r j.h j.gridline))
      time.1.le ne
    exact c.not_ge ((e.event.2.2.1.2.2 w m n).trans l)
  have sides := fun d => read_port j.r j.h e.x (Nineteen.regular j.r j.h j.gridline) (log.intact i y d)
  have eq : j.U.Tr k.read = j.U.Tr (momentInput g j e (log.messages i).time) :=
    log.frozen i y z _ same (fun d => (sides d).1) (fun d => (sides d).2)
      (fun d => (port_clean j.r j.h e.x (Nineteen.regular j.r j.h j.gridline)).2)
  have safe : protectedReads j.r j.h :=
    fun _ _ => Nineteen.transparent j.r j.h j.gridline j.ground.regular
      (j.guarded_handover (Assembly.receiver.room g) init)
  refine ⟨_,first.1,first.2,?_⟩
  have done := delivered j.r j.h _ _ _ _ j.gridline safe e.openAt e.event k
  exact ⟨momentClean g j e ⟨time.1.le,c⟩,done.2.trans eq⟩

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
