module

public import Gacs.Paper.Frontier.ReceiptOnBand
public import Gacs.Paper.Frontier.ReceiptDrainCause

/-! §18.1. Index the two banks by consecutive signed positions. The names of both registers and the decoded posting fields refer to observed data. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen
open Stage Stage.Ballot
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
  {δ : ℝ} (j : Stage a.design δ) {x y : ℤ} {w u v t lo hi : Time} {k l : Bool} {f : Live.Field}

open Live.Mail Live.Mail.Drain
namespace ClearLine
variable {fromRow intoRow : ℕ → ℤ} {i : ℤ} {n : ℕ}

def physical (s : Level) (fromRow intoRow : ℕ → ℤ) (i : ℤ) :=
  if i < (s.Q:ℤ) then fromRow i.toNat else intoRow (i-s.Q).toNat

def land (s : Level) (i : ℤ) := decide ((s.Q:ℤ) ≤ i)
def within (s : Level) (i : ℤ) := 0 ≤ i ∧ i < 2*(s.Q:ℤ)

def decode (s : Level) (k : Bool) (p : Live.Stamp) : Token :=
  ⟨Live.Mail.place s k p.target,p.posted,p.flag⟩

def probe (k : Bool) (f : Live.Field) (i : ℤ) (x : j.L.S) :=
  if within j.s i then (box a j x k (land j.s i) f).map (decode j.s k) else none

def journal (fromRow intoRow : ℕ → ℤ) (k : Bool) (f : Live.Field) (t : Time) : Lane :=
  lane j.A (physical j.s fromRow intoRow) (probe a j k f) t

def pathAt (fromRow intoRow : ℕ → ℤ) (l : Bool) :=
  if l then intoRow else fromRow

theorem splitPos (ok : within j.s i) :
    ∃ (n : ℕ) (l : Bool), n < j.s.Q ∧ i = Drain.offset j.s l n := by
  unfold within at ok
  by_cases home : i < (j.s.Q:ℤ)
  · exact ⟨i.toNat,false,by omega,by simp [Drain.offset];omega⟩
  exact ⟨(i-j.s.Q).toNat,true,by omega,by simp [Drain.offset];omega⟩

theorem onLane (on : n < j.s.Q) (l : Bool) :
    within j.s (Drain.offset j.s l n) := by
  unfold within Drain.offset;split <;> omega

theorem half (on : n < j.s.Q) (l : Bool) : land j.s (Drain.offset j.s l n) = l := by
  cases l <;> simp [land,Drain.offset];omega

theorem atPitch (on : n < j.s.Q) (l : Bool) :
    physical j.s fromRow intoRow (Drain.offset j.s l n) = pathAt fromRow intoRow l n := by
  cases l <;> simp [physical,Drain.offset,pathAt,on]
  
theorem off {x : ℤ} (absent : ¬within j.s x) :
    journal a j fromRow intoRow k f t x = none := by
  unfold journal lane probe;rw [ite_eq_right absent]

theorem raw (on : n < j.s.Q) :
    journal a j fromRow intoRow k f t (Drain.offset j.s l n) =
      (box a j (j.h (pathAt fromRow intoRow l n) t) k l f).map (decode j.s k) := by
  unfold journal lane probe
  rw [ite_eq_left (onLane a j on l),half a j on l,atPitch a j on l]
  rfl
end ClearLine

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

