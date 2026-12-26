module

public import Gacs.Paper.Frontier.ReceiptCoilAcrossStep

/-! §16.4 → §19.4. Reserve exactly one charged cycle of distinct offers before the first final all-sender posting cutoff. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen Stage Stage.Ballot
open Live.Mail Live.Mail.Drain ClearLine
open Loading
namespace Coil
open Channel hiding hollow
set_option maxRecDepth 3200
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
  {δ : ℝ} {j : Stage a.design δ} {r : Line} {f : Live.Field}
  {i y : ℤ} {lo hi w u t : Time} {p b : Token}
local notation "q" => r.q j.s
local notation "turn" => r.land j.s
local notation "X" => sight a j
local notation "L" => Channel.row a j r f
local notation "k" => r.k
local notation "cells" => r.site
local notation "sites" => r.inside j.s
local notation "codeAt" => r.ink j.s

variable {start z m v d₀ d₁ s₀ : Time} {h dst src : ℤ} {sn dn sp dp : ℕ}
local notation "H" => j.s.high
local notation "D" => (r.L:ℤ)
local notation "due" => reportsBy j.s start
local notation "paidAt" => rolling j.s start
variable {endAt y₀ : Time} {α β : ℕ}
local notation "moment" => heightAt j dst dn
local notation "port" => Post.port j dst dn
local notation "mem" => Post.memory j dst dn
local notation "post" => Post.Read j dst d₀ d₁ dn
local notation "label" => ageAt j (cells h)
local notation "faceK" => (!r.k)
variable {high atCut : Time}
local notation "bound" => splitEnd j.s high
local notation "mother" => (Nineteen.place j.s src sn)

theorem priorRoom (body : j.BodyStrip src s₀ high sp) (on : sn < j.s.Q)
    (warm : EarlyStrip.margin j s₀ ≤ z) (date : z ≤ hi) (top : hi ≤ high)
    (old : ageAt j mother z + 450*j.s.Q ≤ j.s.growing)
    (finalAge : ageAt j mother hi + j.s.Q = j.s.growing) :
    ∃ start, z ≤ start ∧ hi = reportsBy j.s start := by
  have early : reportsBy j.s z ≤ hi := by
    by_contra! short
    have run := body.activeFor on (le_self_add.trans warm) date top
    have pay := Reserve.paid (j:=j) (n:=38500*j.s.Q) run
      (fun t v => body.clearFor on (warm.trans v.1) (v.2.trans top))
      (by push_cast;exact short.le)
    have qMin := (stages j.s).1
    omega
  let n := 38500*(j.s.Q:Time)*H
  refine ⟨hi-n,le_tsub_of_add_le_right early,?_⟩
  exact (tsub_add_cancel_of_le (le_add_self.trans early)).symm

theorem serviceCut (body : j.BodyStrip src s₀ high sp)
    (warm : EarlyStrip.margin j s₀ ≤ lo)
    (finish : j.FinishSpan src atCut high sp)
    (on : sn < j.s.Q) (loc : cells h = mother)
    (dawn : lo ≤ z) (top : z ≤ high)
    (old : label z + 450*j.s.Q ≤ j.s.growing) :
    ∃ start hi, z ≤ start ∧ hi = reportsBy j.s start ∧ hi ≤ high ∧
      label hi + j.s.Q = j.s.growing ∧ high ≤ hi+20000*(j.s.Q:Time)*H := by
  rw [loc] at old ⊢
  have day := warm.trans dawn
  obtain ⟨v,⟨after,done⟩,gate⟩ := body.postingEnd on day top old (finish.old on)
  obtain ⟨t,early,paid⟩ := priorRoom body on day after.le done old gate
  refine ⟨t,v,early,paid,done,gate,body.endCost on (day.trans after.le) ?_⟩
  unfold Level.U Level.stop
  omega

theorem postThaw (body : j.BodyStrip src s₀ high sp)
    (finish : j.FinishSpan src atCut high sp)
    (on : sn < j.s.Q) (warm : EarlyStrip.margin j s₀ ≤ hi)
    (loc : cells h = mother) (extra : ∀ v ∈ Set.Ioc bound endAt, (j.A.F (j.h (cells h) v)).frozen.val = 0) :
    ∀ v ∈ Set.Icc hi endAt, (j.A.F (j.h (cells h) v)).frozen.val = 0 := by
  intro v date
  rcases le_or_gt v bound with yes|no
  case inr => exact extra v ⟨no,date.2⟩
  rw [loc]
  rcases le_total v high with time|time
  · exact body.clearFor on (warm.trans date.1) time
  have pos : 0 < H := j.M.P.pos.trans_le j.M.P.ordered
  have came : nearEnd j.s atCut+2817*H < high :=
    (add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num : (2817:Time)<2820) pos) _).trans_eq
      finish.endAt
  exact j.cohort_cold finish.intact.dry finish.intact.safe finish.intact.held
    (came.trans_le time) yes (j.cohort_resident (finish.stays _ ⟨time,yes⟩) on)


end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

