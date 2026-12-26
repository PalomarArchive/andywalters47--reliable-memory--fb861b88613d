module

public import Gacs.Paper.Frontier.ReceiptChannelTriggerDeadline

/-! §19.4. The old observation, and not an arbitrary date in the holding interval, indexes the physical source. Both sides freeze on that call. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section
variable {both : Bool}

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen Stage Stage.Ballot Stage.Pending
open Live.Mail Live.Mail.Drain ClearLine
open Loading Loading.Post Reserve Reserve.Mouth Caller.Field
namespace Channel
set_option maxRecDepth 3200
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
  {δ : ℝ} {j : Stage a.design δ} {o : ℤ} {lo hi cut u v t w : Time}
  {i n pivot : ℕ} {d adj : Bool} {ink : Ribbon.Ink} {p : MapAt}

section
variable
  (strip : ReceiverSpan j o lo hi pivot both) (on : i < j.s.Q)
  (cal : Agenda j o lo hi n cut) (supply : Supply a j o lo hi cut n p)
  (watch : Preserve.watched j i)

include strip on

include cal in
theorem observation (hit : Post.closingRead j o lo hi i w u t) :
    Post.closingRead j o lo hi i u u t := by
  obtain ⟨base,room⟩ := Reserve.lookback a j strip on cal.large hit
  have earlier : lo+j.s.high ≤ base :=
    (add_le_add_left (show lo ≤ EarlyStrip.margin j lo from le_self_add) _).trans room.warm
  have span := Reserve.phases j.s base
  have v := (span.1.trans (span.2.1.trans span.2.2)).trans_lt room.time
  have near : w < u+j.s.high := hit.1.before.trans hit.1.action.short
  have first := (lt_of_add_lt_add_right (earlier.trans_lt (v.trans near))).le
  have d := hit.1.action
  have same : Post.memory j o i u = Post.memory j o i w :=
    congrArg (Caller.bank a.frame j.n) hit.1.held
  have date : heightAt j o i u = heightAt j o i w :=
    congrArg (fun z => (j.A.F z).age.val) hit.1.held
  exact ⟨⟨first,d.before,hit.1.endAt,d,rfl,hit.1.early⟩,
    by rw [same];exact hit.2.1,by rw [same,date];exact hit.2.2⟩

end
variable
  (strip : Stretch j o lo hi pivot) (on : i < j.s.Q)
  (cal : Agenda j o lo hi n cut) (supply : Supply a j o lo hi cut n p)
  (watch : Preserve.watched j i)

include strip on

end Channel

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
