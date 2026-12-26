module

public import Gacs.Paper.Frontier.ReceiptCoilValid

/-! §18.1. Unroll consecutive sweeps in proof integers. Passing a token decreases the label by the amount paid across its incident edge. No serial number enters a register. -/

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
def label : Mark → ℤ
  | hollow h => h
  | ink p => p.home

def gap (d q : ℤ) (a b : Mark) : ℤ :=
  match a,b with
  | _, hollow m => m-label a
  | ink p, ink z => z.home-p.home + if z.home<p.home then q-d else 0
  | hollow h, ink z => z.home-h + if z.home≤h then q-d else 0

variable {d q i : ℤ} {a b c e : Mark}

theorem gap_self (d q : ℤ) (a : Mark) : gap d q a a = 0 := by
  cases a <;> simp [gap,label]

theorem limits (ok : legal d q i a) :
    d ≤ label a ∧ label a < q ∧ label a ≤ i := by
  cases a with
  | hollow n =>
    simp only [legal] at ok
    simp only [label]
    omega
  | ink p =>
    have s := ok.2
    exact ⟨ok.1,s.stop,s.passed⟩

theorem gap_nonneg (ok : legal d q i a) (ok' : legal d q (i+1) b) (rel : fits d q i a b) :
    0 ≤ gap d q a b := by
  have left := limits ok
  have right := limits ok'
  cases a <;> cases b <;>
    simp only [fits,gap,label] at left right rel ⊢ <;> omega

theorem gap_step (ok : legal d q i a) (ok' : legal d q i c)
    (paid : ∃ b, West d q i a b c) : 0 ≤ gap d q c a := by
  obtain ⟨b,gate⟩ := paid
  have h := limits ok
  have g := limits ok'
  rcases gate.2.2 with rfl|m
  · rw [gap_self]
  cases a with
  | ink p =>
    cases c <;> simp only [gap,label] at h g ⊢ <;> split <;> omega
  | hollow n =>
    obtain ⟨p,rfl,l,_⟩ := m
    simp [gap,label,l]

theorem eastGap (nonneg : 0 ≤ d) (wide : d+2 ≤ q) (low : d ≤ i) (far : i+2 < 2*q)
    (ok : legal d q i a) (ok' : legal d q (i+1) b)
    (rel : fits d q i a b) (east : East d q i a b e)
    (fill : ∀ z, b=hollow (i+1) → e=ink z → z.home=i+1) :
    gap d q a e + gap d q e b = gap d q a b := by
  rcases east.2.2 with rfl|⟨lim,⟨p,rfl,h⟩|⟨p,rfl,rfl⟩⟩
  · rw [gap_self,add_zero]
  · rcases h with rfl|⟨rfl,rfl⟩
    · rw [gap_self,zero_add]
    have := fill p rfl rfl
    have h := east.2.1
    simp only [fits] at h
    simp only [gap,label]
    split_ifs <;> omega
  have legal := limits ok'
  have floor := limits ok
  have new := east.2.1
  cases a with
  | hollow m =>
    simp only [label] at floor legal
    simp only [gap,label,fits] at rel new ⊢
    simp only [turn,min_def] at new ⊢
    split_ifs at new ⊢ <;> omega
  | ink x =>
    have ne : x ≠ p := fun e => (lim x rfl).1 (congrArg ink e.symm)
    have h := rel.resolve_left ne
    simp only [label] at floor legal
    simp only [gap,label,fits] at new ⊢
    split_ifs <;> omega

end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime


