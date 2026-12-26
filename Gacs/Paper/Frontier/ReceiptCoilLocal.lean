module

public import Gacs.Paper.Frontier.ReceiptCoilHole

/-! §18.1. The actual triggers at the member preserve the strip through a relay wrap. An old terminal is treated separately. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Twelve
open Gacs.Paper.Uniform.Live.Mail.Drain
namespace Coil
open Spool.Mark ClearLine
set_option maxRecDepth 3200
set_option maxHeartbeats 700000
variable {d q i : ℤ} {x : Lane} {r : ℤ → Mark} {p b : Token} {y : Option Token}

def Joint (d q i : ℤ) (x : Lane) :=
  ∀ a b, x i = some a → x (i+1) = some b →
    Gacs.Paper.Uniform.Live.Mail.Drain.Pair a b ∨ i+1 = q+b.home ∨ (q ≤ i ∧ i+1 < q+d ∧ a.home=q-1 ∧ b.home=d)

structure Choice (d q i : ℤ) (x : Lane) (y : Option Token) : Prop where
  choice : y = coast q x i ∨ Posting q i x y ∨ Respite q i x y
  lampOn : Posting q i x y → lamp q i x
  lease : ∀ p, x i = some p → x (i-1) = none → x (i+1) = some p →
      i+1 = q → y = none → p.home = d

variable (h : Chart d q x r)
include h

theorem Chart.joined (z : ℤ) : Joint d q z x := by
  intro a b left right
  have zero := (h.bounded left).passed
  have low := h.lower left
  have high := (h.bounded right).coming
  have pos := (h.bounded right).stop
  by_cases last : z+1=q+b.home
  · exact .inr (.inl last)
  have n : inside d q z := ⟨by omega,by omega⟩
  have edge := h.front n (by omega)
  rw [h.letter n left,h.letter ⟨by omega,by omega⟩ right] at edge
  rcases edge with a|b|⟨_,_,_⟩
  · exact .inl (.inl a)
  · exact .inl (.inr b)
  exact .inr (.inr (by omega))

theorem Chart.write (on : inside d q i) (gate : Choice d q i x y) :
    Writes d q i r (update d q i (r i) y) := by
  rcases gate.choice with coasted|post|stay
  case inr.inl =>
    have lit := gate.lampOn post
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
    have low := (h.bounded here).start
    exact gate.lease p here blank (memo.resolve_right (by omega)) tall z

end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

