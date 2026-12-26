module

public import Gacs.Paper.Frontier.ReceiptCoilCarry

/-! §18.1. Preserve the next label across a cleared register, including a residual front in transit. -/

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
variable {d q i : ℤ} {x : Lane} {r : ℤ → Mark} {p b : Token}

variable (h : Chart d q x r) (on : inside d q i)
include h on

theorem Chart.clear (seen : x i = some p) (empty : x (i-1) = none)
    (turns : x (i+1) = some p ∨ i=q+p.home)
    (leader : i+1=q → p.home=d) :
    Writes d q i r (hollow (turn d q i p.home)) := by
  have here := h.letter on seen
  have outside : i ≥ q → p.home = max d (i-q) := by
    intro land
    have size := (h.bounded seen).stop
    have low := (h.bounded seen).start
    have := h.size
    have back := h.back on (by omega)
    obtain ⟨n,gap⟩ := h.empty (i:=i-1) ⟨by omega,by have := on.2;omega⟩ empty
    rw [gap,here] at back
    simp only [fits] at back
    omega
  have ld := h.lower seen
  have dimension := h.size
  have sc := h.bounded seen
  have start := sc.start
  have last := sc.stop
  have passed := sc.passed
  have valid : legal d q i (hollow (turn d q i p.home)) := by
    simp only [legal,turn]
    split <;> omega
  refine ⟨valid,?_,?_⟩
  · intro lo
    have back := h.back on lo
    obtain ⟨n,gap⟩ := h.empty (i:=i-1) ⟨by omega,by have := on.2;omega⟩ empty
    have prev := h.valid (i:=i-1) ⟨by omega,by have := on.2;omega⟩
    rw [gap] at prev
    simp only [legal] at prev
    rw [gap,here] at back ⊢
    refine ⟨by rw [sub_add_cancel];exact valid,?_,.inr ⟨by simp,.inr ⟨p,rfl,by rw [sub_add_cancel]⟩⟩⟩
    simp only [fits] at back
    simp only [fits,turn]
    simp only [min_def]
    split_ifs <;> omega
  intro far
  rw [here]
  rcases turns with sent|term
  · have past := (h.bounded sent).coming
    rw [h.letter (i:=i+1) ⟨by omega,by omega⟩ sent]
    refine ⟨valid,?_,.inr (.inl rfl)⟩
    simp only [fits,turn]
    split <;> omega
  obtain ⟨m,right,dest⟩ := h.mobile on far seen term.symm
  rw [right]
  refine ⟨valid,?_,.inr (.inr term)⟩
  simp only [fits,turn]
  split <;> omega

end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
