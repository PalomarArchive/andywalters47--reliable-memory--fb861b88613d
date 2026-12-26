module

public import Gacs.Paper.Frontier.ReceiptCrossStamp

/-! The two source words need not be received at the same date.
When their evidence covers more than all the selected pitches
together, an actual common trigger supplies the required early epoch. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime.Floor
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot Stage.Pending Loading Loading.Post Reserve Reserve.Mouth Channel
set_option maxRecDepth 3800
set_option maxHeartbeats 1700000
variable (g : Goal) (j : Stage (Assembly.receiver.design g) g.val) (e : j.Task)

variable {p : Channel.MapAt} {s : ℕ → Time}

theorem shared (hit : overlap g j e p s) : ∃ i, ∀ d, bothAt g j e p s d i := by
  obtain ⟨z,h⟩ := hit
  let l := z.filter (bothAt g j e p s false)
  let r := z.filter (bothAt g j e p s true)
  have sub : l ∪ r ⊆ z := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have val := Finset.card_le_card sub
  have eq := Finset.card_union_add_card_inter l r
  change z.card < l.card+r.card at h
  obtain ⟨i,ok⟩ := Finset.card_pos.mp (by omega : 0 < (l ∩ r).card)
  obtain ⟨a,b⟩ := Finset.mem_inter.mp ok
  refine ⟨i,fun d => ?_⟩
  cases d
  · exact (Finset.mem_filter.mp a).2
  exact (Finset.mem_filter.mp b).2

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime.Floor
