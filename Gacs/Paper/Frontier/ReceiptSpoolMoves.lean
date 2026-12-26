module

public import Gacs.Paper.Frontier.ReceiptSpoolPin

/-! §18.1. Compatibility of an old sample with a switch pending on the neighbouring pitch. -/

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


def turn (q i h : ℤ) := if h = 0 ∨ q+h = i then min i (q-1) else h-1

def update (q i : ℤ) (before : Mark) (after : Option Token) :=
  match after with
  | some p => ink p
  | none => match before with
    | hollow n => hollow n
    | ink p => hollow (turn q i p.home)

/-- Permission for the left pitch, travelling toward the right.
A new post or pickup after a blank inherits its expected home. -/
def West (q i : ℤ) (a b c : Mark) :=
  good q i c ∧ fits q i c b ∧
  (c = a ∨ match a with
    | hollow n => ∃ p, c = ink p ∧ p.home = n ∧
       (b = hollow n ∨ ∃ r, b = ink r ∧
         (r.home = n+1 ∨ (q ≤ i+1 ∧ r.home+q = i+1)))
    | ink p => b = ink p ∨ i = q+p.home)

/-- Permission for the right pitch. It cannot drop an identical
left copy or pass a left copy beyond its destination. -/
def East (q i : ℤ) (a b d : Mark) :=
  good q (i+1) d ∧ fits q i a d ∧
  (d=b ∨
   ((∀ p, a = ink p → b ≠ ink p ∧ i < q+p.home) ∧
    ((∃ p, d = ink p ∧ (a = ink p ∨ (a = hollow i ∧ b = hollow (i+1)))) ∨
     (∃ p, b = ink p ∧ d = hollow (turn q (i+1) p.home)))))

variable {q i : ℤ} {a b c d : Mark}

/-- If both endpoints already hold a nontrivial next write, the
two writes close the same hole with the same next home. No phase bound. -/
theorem concurrent (far : i+2 < 2*q) (safe : good q i a)
    (west : West q i a b c) (east : East q i a b d)
    (different : c ≠ a) (other : d ≠ b) :
    West q i a d c ∧ East q i c b d := by
  have l := west.2.2.resolve_left different
  obtain ⟨limit,op⟩ := east.2.2.resolve_left other
  cases a with
  | ink p =>
    have ⟨ack,past⟩ := limit p rfl
    exact False.elim (l.elim ack past.ne)
  | hollow n =>
    obtain ⟨p,rfl,home,right⟩ := l
    have scope : Scope q i p := west.1
    obtain ⟨r,rfl,next⟩ := right.resolve_left (by
      rintro rfl
      rcases op with ⟨v,_,h|⟨_,k⟩⟩|⟨v,bad,_⟩
      · contradiction
      · have := scope.passed
        have := Mark.hollow.inj k
        omega
      contradiction)
    have start := scope.start
    have passed := scope.passed
    simp only [good] at safe
    have step : turn q (i+1) r.home = n := by
      unfold turn
      split <;> omega
    have lane : d = hollow n := by
      rcases op with ⟨v,_,h|⟨_,k⟩⟩|⟨v,vr,applyOp⟩
      · contradiction
      · contradiction
      cases Mark.ink.inj vr
      rw [applyOp,step]
    have ne : r ≠ p := by rintro rfl;omega
    subst d
    exact ⟨⟨west.1,home,.inr ⟨p,rfl,home,.inl rfl⟩⟩,
      east.1,home,.inr ⟨by
        rintro p' eq
        cases Mark.ink.inj eq
        exact ⟨fun h => ne (Mark.ink.inj h),by omega⟩,
        .inr ⟨r,rfl,by rw [step]⟩⟩⟩

theorem commute (far : i+2 < 2*q) (safe : good q i a)
    (west : West q i a b c) (east : East q i a b d) :
    West q i a d c ∧ East q i c b d := by
  by_cases l : c=a
  · subst c
    exact ⟨⟨west.1,east.2.1,.inl rfl⟩,east⟩
  by_cases r : d=b
  · subst d
    exact ⟨west,⟨east.1,west.2.1,.inl rfl⟩⟩
  exact concurrent far safe west east l r


end Spool

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

