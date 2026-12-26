module

public import Restored23.Pin

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Stamp23
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Ballot Stage.Pending Gap15 Seventeen.Locus
open WorkBand WorkBand.Cycle WorkBand.Cycle.MailTime WorkBand.Loading WorkBand.Loading.Post
open Gacs.Paper.Uniform Live
open Sunrise23
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4300
set_option maxHeartbeats 1800000

variable {g : Goal} {j : MachineStage g}
    {e : j.Task} {k : Bool} {y : ℤ} {a b c d t hi : Time}


/-- Actual gates at all used addresses. In the second alternative the
sender and receiver may have different pairs of damaged intervals. -/
def contacts (e : j.Task) (hi : Time) (k : Bool) (scan : Ribbon.Ink) :=
  Restored23.received e hi k scan (fun _ => True) ∨
    ∃ ref : Ribbon.Ink, Preserve.Exact (s:=j.s) (Ribbon.receiver305 g).scale ref ∧
      (∃ base, Preserve.readOff j.s base scan ref) ∧ Restored23.offTwo e hi k ref

def covers (j : MachineStage g) (y : ℤ) (t : Time) : Prop :=
  ∀ r, r ≤ t → t < r+Nineteen.lookback j.s → cohort j.r j.h y r

/-- All tests refer to the physical scan of the supported capture.
A hidden scan pays for the entire competing observation interval. -/
def scanned (e : j.Task) (hi t : Time) (k : Bool) (y : ℤ) (c : Time) :=
  let A := Ribbon.receiver305 g
  let scan := scanAt A j y c
  let value := Ribbon.readBand (A.headerWidth j.n) Slot.util scan
  contacts e hi k scan ∧
    (seenLetter j.U.L value → tagged A j e.x (seedAt j.s e.u) hi k
      (decide (y = Ten.shift e.x k j.s.next.B ∧ j.U.L.fits (decoded j.r j.h e.x t) (decoded j.r j.h y t)))) ∧
    (¬seenLetter j.U.L value → covers j y t)

def stamped (e : j.Task) (hi t : Time) (k : Bool) : Prop :=
  ∃ (y : ℤ) (v : Time), Ten.nearSide j.s.next.B e.x k y ∧ Nineteen.last j.r j.h y v t ∧
    ((∃ c, Nineteen.currentWord j.r j.h y c v ∧ scanned e hi t k y c) ∨
     ((¬∃ c, Nineteen.currentWord j.r j.h y c v) ∧ covers j y t ∧
       Restored23.offTwo e hi k (fun _ _ => false)))

def report (e : j.Task) (hi t : Time) (k : Bool) : Prop :=
  Restored23.report e hi t k ∨ (soon g j e t ∧ stamped e hi t k)

def caseAt (e : j.Task) : Prop :=
  ∃ hi a b c d k, early e hi ∧ a ≤ b ∧ b ≤ c ∧ c ≤ d ∧
    report e hi a k ∧ report e hi b (!k) ∧ report e hi c k ∧ report e hi d (!k)

def classGoal (j : MachineStage g) : Prop :=
  ∀ e : j.Task, e.clearWork → Twenty.guarded j.r j.h e.x e.a true →
    Gated.Thin e → (∃ d, Gated.cleanSide e d) → caseAt e → answer e

def remaining (j : MachineStage g) : Prop :=
  ∀ e : j.Task, e.clearWork → Twenty.guarded j.r j.h e.x e.a true →
    Gated.Thin e → (∃ d, Gated.cleanSide e d) → ¬caseAt e → answer e

theorem restore (paid : classGoal j) (rest : remaining j) : MailTime.Window g j := by
  intro e cold wide thin free
  by_cases h : caseAt e
  · exact paid e cold wide thin free h
  exact rest e cold wide thin free h

theorem includes (old : Restored23.caseAt e) : caseAt e := by
  obtain ⟨hi,a,b,c,d,k,span,ab,bc,cd,one,two,three,four⟩ := old
  exact ⟨hi,a,b,c,d,k,span,ab,bc,cd,.inl one,.inl two,.inl three,.inl four⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Stamp23
