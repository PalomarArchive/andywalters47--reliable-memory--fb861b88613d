module

public import Gacs.Paper.Frontier.ReceiptCoilPin

/-! §18.1–4. Neighbouring promised writes commute over the unrolled extension. The wrap is allowed only past the leading sender. -/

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
def turn (d q i h : ℤ) := if h = d ∨ q+h = i then min i (q-1) else h-1

def update (d q i : ℤ) (before : Mark) (after : Option Token) :=
  match after with
  | some p => ink p
  | none => match before with
    | hollow n => hollow n
    | ink p => hollow (turn d q i p.home)

def West (d q i : ℤ) (a b c : Mark) :=
  legal d q i c ∧ fits d q i c b ∧
  (c = a ∨ match a with
    | hollow n => ∃ p, c = ink p ∧ p.home = n ∧
       (b = hollow n ∨ ∃ r, b = ink r ∧
         (r.home = n+1 ∨ (q ≤ i+1 ∧ n=q-1 ∧ r.home=max d (i+1-q))))
    | ink p => b = ink p ∨ i = q+p.home)

def East (d q i : ℤ) (a b e : Mark) :=
  legal d q (i+1) e ∧ fits d q i a e ∧
  (e=b ∨
   ((∀ p, a = ink p → b ≠ ink p ∧ i < q+p.home) ∧
    ((∃ p, e = ink p ∧ (a = ink p ∨ (a = hollow i ∧ b = hollow (i+1)))) ∨
     (∃ p, b = ink p ∧ e = hollow (turn d q (i+1) p.home)))))

variable {d q i : ℤ} {a b c e : Mark}

theorem concurrent (wide : d+2 ≤ q) (far : i+2 < 2*q) (safe : legal d q i a)
    (west : West d q i a b c) (east : East d q i a b e)
    (different : c ≠ a) (other : e ≠ b) :
    West d q i a e c ∧ East d q i c b e := by
  have l := west.2.2.resolve_left different
  obtain ⟨limit,op⟩ := east.2.2.resolve_left other
  cases a with
  | ink p =>
    have ⟨ack,past⟩ := limit p rfl
    exact False.elim (l.elim ack past.ne)
  | hollow n =>
    obtain ⟨p,rfl,home,right⟩ := l
    have scope : Scope q i p := west.1.2
    obtain ⟨r,rfl,next⟩ := right.resolve_left (by
      rintro rfl
      rcases op with ⟨v,_,h|⟨_,k⟩⟩|⟨v,bad,_⟩
      · contradiction
      · have := scope.passed
        have := Spool.Mark.hollow.inj k
        omega
      contradiction)
    have start := scope.start
    have passed := scope.passed
    have least := west.1.1
    simp only [legal] at safe
    have step : turn d q (i+1) r.home = n := by
      unfold turn
      split <;> omega
    have lane : e = hollow n := by
      rcases op with ⟨v,_,h|⟨_,k⟩⟩|⟨v,vr,applyOp⟩
      · contradiction
      · contradiction
      cases Spool.Mark.ink.inj vr
      rw [applyOp,step]
    have ne : r ≠ p := by
      rintro rfl
      rcases next with s|⟨_,_,h⟩ <;> omega
    subst e
    exact ⟨⟨west.1,home,.inr ⟨p,rfl,home,.inl rfl⟩⟩,
      east.1,home,.inr ⟨by
        rintro p' eq
        cases Spool.Mark.ink.inj eq
        exact ⟨fun h => ne (Spool.Mark.ink.inj h),by omega⟩,
        .inr ⟨r,rfl,by rw [step]⟩⟩⟩

theorem commute (wide : d+2 ≤ q) (far : i+2 < 2*q) (safe : legal d q i a)
    (west : West d q i a b c) (east : East d q i a b e) :
    West d q i a e c ∧ East d q i c b e := by
  by_cases l : c=a
  · subst c
    exact ⟨⟨west.1,east.2.1,.inl rfl⟩,east⟩
  by_cases r : e=b
  · subst e
    exact ⟨west,⟨east.1,west.2.1,.inl rfl⟩⟩
  exact concurrent wide far safe west east l r

end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime


