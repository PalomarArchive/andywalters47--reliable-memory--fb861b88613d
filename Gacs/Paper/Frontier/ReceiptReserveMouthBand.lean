module

public import Gacs.Paper.Frontier.ReceiptReserveMouthSpan

/-! §19.4. At any eligible read, the same physical donor path yields active service from its recent 200Q lookback. The deadline test needs just one lower safe bound per pitch. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot
open Loading
namespace Reserve
variable {D : Design} {δ : ℝ} {j : Stage D δ} {o x : ℤ}
  {pivot i n m : ℕ} {w u v t lo hi : Time} {d : Bool}

open Loading.Post Caller.Field ClearLine
namespace Mouth
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
  {δ : ℝ} (j : Stage a.design δ)
  {k : Bool} {lo hi start finish beginAt anchor cut base stop : Time} {head n : ℕ}
  {ink : Ribbon.Ink}
local notation "Donor" => Post.body j o (!k)

variable (b : Stretch j o lo hi pivot) (on : i < j.s.Q)
  (cal : Agenda j o lo hi n cut)
  (path : Span a j o lo k n start finish head beginAt anchor cut ink)
include b on cal path

theorem serviceAt (call : Post.Read j o lo hi i stop u t)
    (after : Live.margin j.s ≤ heightAt j o i stop) (last : stop ≤ cut) :
    ∃ base, anchor ≤ base ∧ base ≤ stop ∧ Run a j o lo hi i k start finish head beginAt cut base stop := by
  obtain ⟨base,window⟩ := budgetAt a j b on cal.large call after
  have span := (phases j.s base)
  have from' := (span.1.trans (span.2.1.trans span.2.2)).trans window.time.le
  have anchorFirst : anchor ≤ base := by
    by_contra! order
    have hold := b.strip.monotone on (le_self_add.trans window.warm)
      order.le (path.till.trans cal.last)
    have := path.seed i on
    have := window.age
    change heightAt j o i base ≤ heightAt j o i anchor at hold
    omega
  have small : heightAt j o i stop < j.s.compute :=
    lt_of_eq_of_lt (congrArg (fun z => (j.A.F z).age.val) call.held).symm call.early
  exact ⟨base,anchorFirst,from',path.path,path.first,path.entered.trans anchorFirst,
    window,last,cal.last,small⟩

end Mouth
end Reserve

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
