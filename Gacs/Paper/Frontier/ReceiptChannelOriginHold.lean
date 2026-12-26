module

public import Gacs.Paper.Frontier.ReceiptChannelOriginForward

/-! §18.1. Advance the sender information across subsequent calls, including their actual physical lookbacks. A held slot may be reused or cleared. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen Stage Stage.Ballot
open Live.Mail Live.Mail.Drain ClearLine
namespace Channel
set_option maxRecDepth 3200
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
  {δ : ℝ} {j : Stage a.design δ} {r : Line} {f : Live.Field}
  {i y : ℤ} {lo hi w u t : Time} {p b : Token}
local notation "q" => r.q j.s
local notation "turn" => r.land j.s
local notation "X" => sight a j
local notation "L" => row a j r f
local notation "k" => r.k
local notation "cells" => r.site
local notation "sites" => r.inside j.s
local notation "codeAt" => r.ink j.s
open Reserve.Bus Loading.Post
local notation "Bank" => Caller.bank a.frame j.n
variable {v T : Time} {h : ℤ}
local notation "kept" => Covers a j r f w T h
variable (path : Survey a j r f lo hi) (valid : ∀ t ∈ Set.Icc lo hi, Valid a j r f t)
    (wire : f = .util → Connected a j r lo hi)
include path valid wire

omit path valid wire in
theorem unspent (novel : Novel a j r f w p) (start : p.home ≤ i)
    (near : w < u+j.s.high) (hit : L u i = some p) : w ≤ u := by
  by_contra! before
  rcases start.eq_or_lt with eq|less
  · exact novel.2 u near before (eq.symm ▸ hit)
  exact novel.1.2.2 i less u near before.le hit

omit valid wire in
theorem firstCopy (novel : Novel a j r f w p) (early : lo+j.s.high ≤ w)
    (on : sites i) (start : p.home ≤ i)
    (whenAt : w ≤ v) (last : v ≤ hi) (hit : L v i = some p) :
    ∃ t u, w ≤ t ∧ t ≤ v ∧ switch j.h (cells i) t ∧ L t i = some p ∧
      w < u+j.s.high ∧ PhysicalRead j.A (cells i) u t ∧ L u i ≠ some p := by
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have first := (lt_add_of_pos_right lo pos).trans_le early
  have active := occupied path ((first.le.trans whenAt).trans last) on
  rcases start.eq_or_lt with home|more
  · subst i
    obtain ⟨u,read⟩ := active.read_switch first (whenAt.trans last) novel.1.1
    have d := physical read
    exact ⟨w,u,le_rfl,whenAt,novel.1.1,novel.1.2.1,d.short,d,novel.2 u d.short d.before⟩
  let P : j.L.S → Prop := fun x => tap a j r f i x ≠ some p
  have blank : P (j.h (cells i) w) := novel.1.2.2 _ more w (lt_add_of_pos_right w pos) le_rfl
  have here : ¬P (j.h (cells i) v) := fun no => no hit
  obtain ⟨t,late,byEnd,flip,same,prior⟩ :=
    firstExit j.ground.regular.right j.ground.regular.finite whenAt blank here
  obtain ⟨u,read⟩ := active.read_switch (first.trans late) (byEnd.trans last) flip
  have d := physical read
  have near := late.trans d.short
  refine ⟨t,u,late.le,byEnd,flip,not_not.mp same,near,d,?_⟩
  rcases le_total u w with e|e
  · exact novel.1.2.2 _ more u near e
  exact prior u e d.before

end Channel

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
