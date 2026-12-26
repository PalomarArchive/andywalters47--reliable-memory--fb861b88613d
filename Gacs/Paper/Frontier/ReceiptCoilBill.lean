module

public import Gacs.Paper.Frontier.ReceiptCoilBook

/-! §18.1. Only two extra sweeps can be outstanding, one before the head and one before the terminal boundary. -/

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

variable {d q i : ℤ} {x : Lane} {r : ℤ → Mark} {a b : Mark} {score : ℤ → ℤ}

def pad (q i : ℤ) (a : Mark) :=
  if label a=i then 0 else if label a+q=i then 2*q else q

theorem toll (low : 0 ≤ d) (narrow : d+2 ≤ q) (far : i+2 < 2*q)
    (ok : legal d q i a) (ok' : legal d q (i+1) b) (rel : fits d q i a b) :
    gap d q a b ≤ 1 + pad q (i+1) b - pad q i a := by
  have l := limits ok
  have n := limits ok'
  cases a with
  | hollow k =>
    cases b <;> simp only [fits,legal,pad,label,gap] at rel l n ok ok' ⊢ <;> omega
  | ink p =>
    have finish := ok.2.coming
    cases b with
    | hollow m =>
      simp only [fits,legal,pad,label,gap] at rel l n ok' ⊢
      omega
    | ink z =>
      have endAt := ok'.2.coming
      simp only [pad,label,gap] at l n ⊢
      rcases rel with rfl|near|mark <;> omega

theorem bill (h : Chart d q x r) (cs : Census d q r score)
    {b : ℤ} (start : d ≤ b) (after : b ≤ i) (far : i+1<2*q) :
    score b ≤ score i ∧ score i ≤ score b + 4*q := by
  suffices score b ≤ score i ∧
      score i ≤ score b + (i-b) + pad q i (r i) - pad q b (r b) by
    have startD := h.start
    unfold pad at this
    omega
  generalize height : (i-b).toNat = n
  induction n generalizing i with
  | zero =>
    rw [show i=b by omega]
    omega
  | succ n ih =>
    obtain ⟨i,rfl⟩ : ∃ j : ℤ, i=j+1 := ⟨i-1,by omega⟩
    have on : inside d q i := ⟨by omega,by omega⟩
    have nxt : inside d q (i+1) := ⟨by omega,by omega⟩
    have a := h.valid on
    have v := h.valid nxt
    have k := h.front on (by omega)
    have o := toll h.start h.size (by omega) a v k
    have z := gap_nonneg a v k
    have e := cs i on.1 (by omega)
    have := ih (i:=i) (by omega) (by omega) (by omega)
    omega


end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

