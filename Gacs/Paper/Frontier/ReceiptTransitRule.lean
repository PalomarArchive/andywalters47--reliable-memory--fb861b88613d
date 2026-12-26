module

public import Gacs.Paper.Frontier.ReceiptDrainOrder

/-! §18.1. For an active lane, a read can make a fresh local posting from empty or use the same physical motion as before. A leading sender can also retain a nonfinal stamp across a blank rear. A present predecessor prevents an empty result, even if a new local post takes priority. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Live.Mail Live.Mail.Drain
namespace ClearLine
variable {s : Level} {S D : Type} {A : Scene s S D} {lo hi u v t : Time}
  {axis : ℤ → ℤ} {takeAt : ℤ → S → Option Token}
  {p : Token} {q i : ℤ}

def Posting (q i : ℤ) (x : Lane) (y : Option Token) :=
  x i = none ∧ i < q ∧ ∃ p, y = some p ∧ p.home = i

/-- The leading exception cannot remove any present rear stamp. -/
structure Respite (q i : ℤ) (x : Lane) (y : Option Token) : Prop where
  atHead : i = q-1
  rear : x (i-1) = none
  old : x i ≠ none
  stays : y = x i
  active : y ≠ coast q x i

structure Flow (q i : ℤ) (x : Lane) (y : Option Token) : Prop where
  old : scopedRow q x
  rear : joinedRow q x (i-1)
  ahead : joinedRow q x i
  choice : y = coast q x i ∨ Posting q i x y ∨ Respite q i x y

structure Service (A : Scene s S D) (axis : ℤ → ℤ) (takeAt : ℤ → S → Option Token)
    (lo hi : Time) (q : ℤ) : Prop where
  run : ∀ i, 0 ≤ i → i < 2*q → MemberRun A (axis i) lo hi
  legal : ∀ t ∈ Set.Icc lo hi, scopedRow q (lane A axis takeAt t)
  step : ∀ i, 0 ≤ i → i < 2*q → ∀ u t, lo ≤ u → t ≤ hi →
    PhysicalRead A (axis i) u t →
    Flow q i (lane A axis takeAt u) (lane A axis takeAt t i)


namespace Flow
variable {x : Lane} {y : Option Token}
  (gate : Flow q i x y)
include gate

theorem causes : Turn q i x y ∨ Posting q i x y ∨ Respite q i x y := by
  rcases gate.choice with rfl|h
  · exact .inl (coastTurn gate.old gate.rear gate.ahead)
  exact .inr h

theorem waitFor (now : x i = some p) (mobile : i < q+p.home)
    (later : x (i+1) ≠ some p) : y = some p := by
  rcases gate.choice with rfl|⟨h,_⟩|hold
  · simp [coast,now,later,mobile.ne]
  · rw [h] at now;contradiction
  exact hold.stays.trans now

theorem passing (incoming : x (i-1) = some p) (ok : i ≤ q+p.home) :
    ∃ b, y = some b ∧ (b = p ∨ p.home < b.home) := by
  rcases gate.choice with rfl|⟨_,_,b,e,d⟩|hold
  · exact (coastTurn gate.old gate.rear gate.ahead).offer _ incoming ok
  · have := (gate.old incoming).passed
    exact ⟨_,e,.inr (by omega)⟩
  rw [hold.rear] at incoming;contradiction

end Flow
end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

