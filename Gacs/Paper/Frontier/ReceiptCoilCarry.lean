module

public import Gacs.Paper.Frontier.ReceiptCoilOrigin

/-! §18.1. A mobile relay can meet the preceding tail. The ordinary terminal exception still requires the genuine addressed slot. -/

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


theorem Chart.carry (seen : x (i-1) = some p) (arrives : i ≤ q+p.home)
    (different : x i ≠ some p)
    (go : ∀ a, x i = some a → x (i+1) = some a ∨ i=q+a.home) :
    Writes d q i r (ink p) := by
  have m := h.bounded seen
  have sent := m.passed
  have initial := m.start
  have sc : Scope q i p := ⟨m.start,m.stop,by omega,arrives⟩
  have low := h.lower seen
  have lo : d < i := by omega
  have fit : d ≤ p.home ∧ Scope q i p := ⟨low,sc⟩
  have prev := h.letter (i:=i-1) ⟨by omega,by have := on.2;omega⟩ seen
  have diff : r i ≠ ink p := by
    intro same
    exact different ((h.exactAt _ on).symm.trans (congrArg Spool.cell same))
  refine ⟨fit,?_,?_⟩
  · intro _
    rw [prev]
    refine ⟨by rw [sub_add_cancel]; exact fit,.inl rfl,.inr ⟨?_,.inl ⟨p,rfl,.inl rfl⟩⟩⟩
    rintro z eq
    cases Spool.Mark.ink.inj eq
    exact ⟨diff,by omega⟩
  intro far
  have before := h.back on lo
  rw [prev] at before
  cases old : x i with
  | none =>
    obtain ⟨n,hole⟩ := h.empty on old
    rw [hole] at before
    have label : p.home=n := before
    exact h.fill on hole fit label (by intros;omega) far
  | some b =>
    have active := h.letter on old
    rw [active] at before ⊢
    have stop := (h.bounded old).coming
    have no : p ≠ b := by rintro rfl;contradiction
    rcases go _ old with ack|terminal
    · rw [h.letter ⟨by omega,by omega⟩ ack]
      have beyond := (h.bounded ack).coming
      refine ⟨fit,.inr ?_,.inr (.inl rfl)⟩
      rcases before.resolve_left no with near|⟨_,_,_⟩ <;> omega
    obtain ⟨d,right,dest⟩ := h.mobile on far old terminal.symm
    have high : p.home=q-1 := by
      rcases before with eq|suc|⟨head,_⟩
      · contradiction
      · omega
      exact head
    rw [right]
    have := h.lower old
    refine ⟨fit,.inr (.inr ?_),.inr (.inr terminal)⟩
    omega

end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

