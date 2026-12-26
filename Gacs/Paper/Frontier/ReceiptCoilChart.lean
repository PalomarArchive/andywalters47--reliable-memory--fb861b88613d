module

public import Gacs.Paper.Frontier.ReceiptCoilMoves

/-! §18.1. Labelled and physical observations on one oriented arm. -/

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
structure Chart (d q : ℤ) (x : Lane) (r : ℤ → Mark) : Prop where
  row : rowOK d q r
  exactAt : ∀ i, inside d q i → Spool.cell (r i) = x i
  bounded : scopedRow q x
  lower : ∀ ⦃i p⦄, x i = some p → d ≤ p.home
  size : d+2 ≤ q
  start : 0 ≤ d

structure Writes (d q i : ℤ) (r : ℤ → Mark) (z : Mark) : Prop where
  valid : legal d q i z
  east : d < i → East d q (i-1) (r (i-1)) (r i) z
  west : i+2 < 2*q → West d q i (r i) (r (i+1)) z

variable {d q i : ℤ} {x : Lane} {r : ℤ → Mark} {p b : Token}

variable (h : Chart d q x r)
include h

theorem Chart.valid (on : inside d q i) : legal d q i (r i) :=
  h.row.1 _ on.1 on.2

theorem Chart.back (on : inside d q i) (start : d < i) : fits d q (i-1) (r (i-1)) (r i) := by
  unfold inside at on
  simpa only [sub_add_cancel] using h.row.2 (i-1) (by omega) (by omega)

theorem Chart.front (on : inside d q i) (far : i+2 < 2*q) : fits d q i (r i) (r (i+1)) :=
  h.row.2 i on.1 far

theorem Chart.letter (on : inside d q i) (seen : x i = some p) : r i = ink p := by
  rw [←h.exactAt i on] at seen
  cases z : r i with
  | hollow n => rw [z] at seen; contradiction
  | ink a => rw [z] at seen; exact congrArg ink (Option.some.inj seen)

theorem Chart.empty (on : inside d q i) (seen : x i = none) : ∃ n, r i = hollow n := by
  rw [←h.exactAt i on] at seen
  cases z : r i with
  | hollow n => exact ⟨n,rfl⟩
  | ink a => rw [z] at seen; contradiction

theorem Chart.stays (on : inside d q i) : Writes d q i r (r i) := by
  have ok := h.valid on
  exact ⟨ok,fun e => ⟨by rw [sub_add_cancel];exact ok,h.back on e,.inl rfl⟩,
    fun w => ⟨ok,h.front on w,.inl rfl⟩⟩

theorem Chart.wait (on : inside d q i) :
    Writes d q i r (update d q i (r i) (x i)) := by
  rw [← h.exactAt _ on]
  have v := h.stays on
  cases z : r i <;> rw [z] at v <;> exact v

theorem Chart.mobile (on : inside d q i) (far : i+2 < 2*q) (next : x i = some p)
    (stop : q+p.home = i) : ∃ d, r (i+1) = ink d ∧ d.home+q = i+1 := by
  have rel := h.front on far
  have pos := h.valid (i:=i+1) ⟨by have := on.1; omega,by omega⟩
  rw [h.letter on next] at rel
  cases z : r (i+1) with
  | hollow n =>
    rw [z] at rel pos
    simp only [fits,legal] at rel pos
    have a := (h.bounded next).start
    omega
  | ink d =>
    rw [z] at rel pos
    refine ⟨d,rfl,?_⟩
    have ahead : Scope q (i+1) d := pos.2
    have := ahead.coming
    have := h.lower next
    rcases rel with rfl|near|⟨_,endAt,_⟩ <;> omega

end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime


