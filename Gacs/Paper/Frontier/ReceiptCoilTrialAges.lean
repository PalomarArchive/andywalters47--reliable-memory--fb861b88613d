module

public import Gacs.Paper.Frontier.ReceiptCoilTrialPin

/-! §19.4. Duration charge for one interval of unsafe renewals. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section
variable {both : Bool}

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen Stage Stage.Ballot
open Live.Mail Live.Mail.Drain ClearLine
open Loading
namespace Coil
open Channel hiding hollow
set_option maxRecDepth 3200
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
  {δ : ℝ} {j : Stage a.design δ} {o : ℤ} {lo hi cut u b : Time}
  {pivot i n base m : ℕ}
variable (strip : ReceiverSpan j o lo hi pivot both) (on : i < j.s.Q)
  (cal : Reserve.Mouth.Agenda j o lo hi n cut) (large : Live.margin j.s ≤ base)
include strip on cal large

theorem warmRisk (changeAt : Risk j o lo hi cut i base n u) :
    EarlyStrip.margin j lo ≤ u ∧ u ≤ hi := by
  obtain ⟨w,t,_,call,_,_,current,_⟩ := changeAt
  refine ⟨?_,call.action.before.le.trans call.endAt⟩
  by_contra! early
  have bound : w ≤ lo+2821*j.s.high := calc
    _ ≤ (lo+2820*j.s.high)+j.s.high :=
      call.before.le.trans (call.action.short.le.trans (add_le_add_left early.le _))
    _ = _ := by ring
  have drift := strip.drift (k:=2821) on le_rfl call.start
    (call.before.le.trans call.endAt) (by rw [Nat.cast_ofNat]; exact bound)
  have same : heightAt j o i u = heightAt j o i w :=
    congrArg (fun x => (j.A.F x).age.val) call.held
  have start := strip.small on; have m := strip.modest on; change _ ≤ Live.margin j.s+_ at m
  have ample : 1024*j.s.Q ≤ Live.margin j.s := Nat.mul_le_mul_right _ cal.large
  have := (stages j.s).1
  unfold Live.quiet at current
  omega

/-- Count only ages that can be held while the particular renewal
is still unexpired. Use the rank at the first thawed date in the
interval. There is no assumption that this rank is an offered age. -/
theorem chargeTrial (changeAt : Risk j o lo hi cut i base n u)
    {N : ℕ} (dated : u ∈ Set.Icc b (b+(N:Time)*j.s.high))
    (prior : heightAt j o i u ≤ m) (recent : m < heightAt j o i u + Live.quiet j.s) :
    let first := heightAt j o i (max (EarlyStrip.margin j lo) b)
    first ≤ m ∧ m < first + blockCost j.s N := by
  obtain ⟨thawed,final⟩ := warmRisk strip on cal large changeAt
  have time := max_le thawed dated.1
  have warm : EarlyStrip.margin j lo ≤ max (EarlyStrip.margin j lo) b := le_max_left _ _
  have slow : heightAt j o i (max (EarlyStrip.margin j lo) b) ≤ heightAt j o i u :=
    strip.strip.monotone on warm time final
  have paid := Reserve.pay (n:=N) strip on warm time final
    (dated.2.trans (add_le_add_left (le_max_right _ _) _))
  dsimp only [blockCost]
  omega

end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
