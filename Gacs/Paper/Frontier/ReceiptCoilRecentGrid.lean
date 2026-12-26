module

public import Gacs.Paper.Frontier.ReceiptCoilRecentDates

/-! §16.4 → §18.4. Some one of six older clock tickets pays for the strict rise. Use it without assuming which phase won. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen Stage Stage.Ballot
open Live.Mail Live.Mail.Drain ClearLine
namespace Coil
open Channel hiding hollow
set_option maxRecDepth 3200
private theorem beforeGrid {g : Time → ℕ} {x : Time} (s : Level) (n : ℕ)
    (gain : g x < g (x+(n:Time)*(2000*s.Q*s.high))) :
    ∃ y, x ≤ y ∧ raisedAt s y ≤ x+(n:Time)*(2000*s.Q*s.high) ∧ g y < g (raisedAt s y) := by
  induction n with
  | zero => simp at gain
  | succ n ih =>
    let z := x+(n:Time)*(2000*s.Q*s.high)
    have bound : x ≤ z := le_self_add
    have step : x+((n+1:ℕ):Time)*(2000*s.Q*s.high) = raisedAt s z := by
      unfold z raisedAt
      push_cast
      ring
    rw [step] at gain ⊢
    rcases lt_or_ge (g z) (g (raisedAt s z)) with h|h
    · exact ⟨z,bound,le_rfl,h⟩
    obtain ⟨y,l,v,c⟩ := ih (gain.trans_le h)
    exact ⟨y,l,v.trans le_self_add,c⟩

theorem riseSlot {g : Time → ℕ} {x : Time} (s : Level)
    (rise : g x < g (sideJump s x)) :
    ∃ y, x ≤ y ∧ raisedAt s y ≤ sideJump s x ∧ g y < g (raisedAt s y) := by
  rw [show sideJump s x=x+((6:ℕ):Time)*(2000*s.Q*s.high) by
    unfold sideJump;push_cast;ring] at rise ⊢
  exact beforeGrid s 6 rise

variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
  {δ : ℝ} {j : Stage a.design δ} {r : Line} {f : Live.Field}
  {i y : ℤ} {lo hi w u t : Time} {p : Token}
local notation "q" => r.q j.s
local notation "turn" => r.land j.s
local notation "X" => sight a j
local notation "L" => Channel.row a j r f
local notation "k" => r.k
local notation "cells" => r.site
local notation "sites" => r.inside j.s
local notation "codeAt" => r.ink j.s

variable {x z v y₀ : Time} {h : ℤ}
local notation "H" => j.s.high
local notation "D" => (r.L:ℤ)
local notation "firstDate" => levelAt j.s q z
local notation "riseAt" => raisedAt j.s x
local notation "endDate" => ticket j.s q x
local notation "age" => ageAt j (cells h)
variable (b : Span a j r f lo hi z h)
include b

end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
