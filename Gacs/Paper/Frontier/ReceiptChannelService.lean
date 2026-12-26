module

public import Gacs.Paper.Frontier.ReceiptChannelDeposit

/-! §18.1. Apply the 17q switch bound with q = Q+L. The padding is always empty
and has no outgoing mail. Only the site of the first sender supplies its clock. -/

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

def axis (r : Line) (i : ℤ) := if (r.L:ℤ) ≤ i then r.site i else r.site r.L

theorem axis_real (on : (r.L:ℤ) ≤ i) : axis r i = cells i := ite_eq_left on

theorem proj (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)) (j : Stage a.design δ)
    (r : Line) (f : Live.Field) (t : Time) :
    ClearLine.lane (busy j.A) (axis r) (tap a j r f) t = row a j r f t := by
  funext i
  by_cases on : r.inside j.s i
  · unfold row ClearLine.lane
    rw [axis_real on.1];rfl
  unfold row ClearLine.lane tap
  rw [ite_eq_right on,ite_eq_right on]

theorem hollow (ok : Valid a j r f u) (padding : i < r.L) :
    ClearLine.Flow q i (L u) (L t i) := by
  have before : L u (i-1) = none := off (fun h => by have := h.1;omega)
  have atNow : L u i = none := off (fun h => padding.not_ge h.1)
  refine ⟨ok.range.scope,?_,?_,.inl ?_⟩
  · intro _ _ h;rw [before] at h;contradiction
  · intro _ _ h;rw [atNow] at h;contradiction
  rw [off (i:=i) (t:=t) (fun h => padding.not_ge h.1),coast,atNow]
  dsimp only
  rw [before,ite_self]

def stop (j : Stage a.design δ) (r : Line) (w : Time) :=
  w + 17*((r.q j.s).toNat:Time)*j.s.high

end Channel

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
