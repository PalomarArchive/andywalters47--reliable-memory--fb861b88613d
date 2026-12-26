module

public import Gacs.Paper.Frontier.ReceiptSpoolOrigin

/-! §18.1. Physical incoming transfer inherits the released predecessor's tag. Receiver turns are allowed at their own landing positions. -/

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


theorem Chart.carry (seen : x (i-1) = some p) (arrives : i ≤ q+p.home)
    (different : x i ≠ some p)
    (go : ∀ a, x i = some a → x (i+1) = some a ∨ i=q+a.home) :
    Writes q i r (ink p) := by
  have m := h.legal seen
  have sent := m.passed
  have initial := m.start
  have sc : Scope q i p := ⟨m.start,m.stop,by omega,arrives⟩
  have lo : 0 < i := by omega
  have prev := h.letter (i:=i-1) ⟨by omega,by have := on.2;omega⟩ seen
  have diff : r i ≠ ink p := by
    intro same
    exact different ((h.exactAt _ on).symm.trans (congrArg cell same))
  refine ⟨sc,?_,?_⟩
  · intro _
    rw [prev]
    refine ⟨by rw [sub_add_cancel]; exact sc,.inl rfl,.inr ⟨?_,.inl ⟨p,rfl,.inl rfl⟩⟩⟩
    rintro z eq
    cases Mark.ink.inj eq
    exact ⟨diff,by omega⟩
  intro far
  have before := h.back on lo
  rw [prev] at before
  cases old : x i with
  | none =>
    obtain ⟨n,hole⟩ := h.empty on old
    rw [hole] at before
    have label : p.home=n := before
    exact h.fill on hole sc label (by intros;omega) far
  | some b =>
    have active := h.letter on old
    rw [active] at before ⊢
    have stop := (h.legal old).coming
    have no : p ≠ b := by rintro rfl;contradiction
    rcases go _ old with ack|terminal
    · rw [h.letter ⟨by omega,by omega⟩ ack]
      have beyond := (h.legal ack).coming
      exact ⟨sc,.inr (.inl (before.resolve_left no |>.resolve_right (by rintro ⟨_,y⟩;omega))),
        .inr (.inl rfl)⟩
    obtain ⟨d,right,dest⟩ := h.mobile on far old terminal.symm
    have high : p.home=q-1 := by
      rcases before with eq|suc|⟨head,_⟩
      · contradiction
      · omega
      exact head
    rw [right]
    exact ⟨sc,.inr (.inr ⟨high,dest⟩),.inr (.inr terminal)⟩

end Spool

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime


