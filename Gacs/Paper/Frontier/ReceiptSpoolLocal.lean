module

public import Gacs.Paper.Frontier.ReceiptSpoolHole

/-! §18.1–4. At a single old observation the neighbouring original labels, lamp and leading lease suffice for the write permission. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Twelve
open Gacs.Paper.Uniform.Live.Mail.Drain
namespace Spool
open Mark
set_option maxRecDepth 3200

open ClearLine
variable {q i : ℤ} {x : Lane} {r : ℤ → Mark} {p b : Token} {y : Option Token}

variable (h : Chart q x r)
include h

theorem Chart.joined (z : ℤ) : joinedRow q x z := by
  intro a b left right
  have zero := (h.legal left).range
  have high := (h.legal right).coming
  have pos := (h.legal right).stop
  by_cases last : z+1=q+b.home
  · exact .inr last
  have n : inside q z := ⟨zero.1,by omega⟩
  have edge := h.front n (by omega)
  rw [h.letter n left,h.letter ⟨by omega,by omega⟩ right] at edge
  rcases edge with a|b|⟨_,c⟩
  · exact .inl (.inl a)
  · exact .inl (.inr b)
  omega

theorem Chart.write (on : inside q i) (gate : Flow q i x y)
    (lampOn : Posting q i x y → lamp q i x)
    (lease : ∀ p, x i = some p → x (i-1) = none → x (i+1) = some p →
      i+1 = q → y = none → p.home = 0) :
    Writes q i r (update q i (r i) y) := by
  rcases gate.choice with coasted|post|stay
  case inr.inl =>
    have lit := lampOn post
    obtain ⟨blank,inRange,p,rfl,home⟩ := post
    exact h.release on blank inRange home lit
  case inr.inr =>
    rw [stay.stays]
    exact h.wait on
  by_cases keep : y = x i
  · rw [keep]; exact h.wait on
  have mobile : y = x (i-1) ∧ ready q i x ∧
      (∀ a, x i = some a → x (i+1) = some a ∨ i=q+a.home) := by
    rw [coast] at coasted
    cases m : x i with
    | none =>
      rw [m] at coasted keep
      dsimp only at coasted
      split at coasted
      next g => exact ⟨coasted,g,fun _ bad => by contradiction⟩
      contradiction
    | some p =>
      rw [m] at coasted keep
      dsimp only at coasted
      split at coasted
      next g => exact ⟨coasted,g.1,by rintro a eq; cases Option.some.inj eq; exact g.2⟩
      contradiction
  obtain ⟨swap,free,go⟩ := mobile
  cases z : y with
  | some p =>
    have seen := swap.symm.trans z
    exact h.carry on seen (free _ seen) (fun same => keep (z.trans same.symm)) go
  | none =>
    have blank := swap.symm.trans z
    obtain ⟨p,here⟩ := Option.ne_none_iff_exists'.mp (show x i ≠ none by rw [←z]; exact Ne.symm keep)
    rw [h.letter on here]
    have memo := go _ here
    apply h.clear on here blank memo
    intro tall
    have low := (h.legal here).start
    exact lease p here blank (memo.resolve_right (by omega)) tall z

end Spool

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
