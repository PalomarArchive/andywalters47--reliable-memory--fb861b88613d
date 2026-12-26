module

public import Gacs.Paper.Frontier.ReceiptSpoolCarry

/-! §18.1–4. Clearing at a sender or landing records the next expected address. Only the leading gap needs the two-Q age guard. -/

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
variable {q i : ℤ} {x : Lane} {r : ℤ → Mark} {p b : Token}

variable (h : Chart q x r) (on : inside q i)
include h on

theorem Chart.clear (seen : x i = some p) (empty : x (i-1) = none)
    (turns : x (i+1) = some p ∨ i=q+p.home)
    (leader : i+1=q → p.home=0) :
    Writes q i r (hollow (turn q i p.home)) := by
  have here := h.letter on seen
  have outside : i ≥ q → i = q+p.home := by
    intro land
    have size := (h.legal seen).stop
    have low := (h.legal seen).start
    have back := h.back on (by omega)
    obtain ⟨n,gap⟩ := h.empty (i:=i-1) ⟨by omega,by have := on.2;omega⟩ empty
    rw [gap,here] at back
    simp only [fits] at back
    omega
  have sc := h.legal seen
  have start := sc.start
  have last := sc.stop
  have passed := sc.passed
  have valid : good q i (hollow (turn q i p.home)) := by
    simp only [good,turn]
    split <;> omega
  refine ⟨valid,?_,?_⟩
  · intro lo
    have back := h.back on lo
    obtain ⟨n,gap⟩ := h.empty (i:=i-1) ⟨by omega,by have := on.2;omega⟩ empty
    have prev := h.valid (i:=i-1) ⟨by omega,by have := on.2;omega⟩
    rw [gap] at prev
    simp only [good] at prev
    rw [gap,here] at back ⊢
    refine ⟨by rw [sub_add_cancel];exact valid,?_,.inr ⟨by simp,.inr ⟨p,rfl,by rw [sub_add_cancel]⟩⟩⟩
    simp only [fits] at back
    simp only [fits,turn]
    simp only [min_def]
    split_ifs <;> omega
  intro far
  rw [here]
  rcases turns with sent|term
  · have past := (h.legal sent).coming
    rw [h.letter (i:=i+1) ⟨by omega,by omega⟩ sent]
    refine ⟨valid,?_,.inr (.inl rfl)⟩
    simp only [fits,turn]
    split <;> omega
  obtain ⟨d,right,dest⟩ := h.mobile on far seen term.symm
  rw [right]
  refine ⟨valid,?_,.inr (.inr term)⟩
  simp only [fits,turn]
  split <;> omega

end Spool

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime



