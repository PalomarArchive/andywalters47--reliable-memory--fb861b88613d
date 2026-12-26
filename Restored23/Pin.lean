module

public import Alternating23.Pin
public import Gacs.Paper.Frontier.ReceiptRestartGoal
public import Gacs.Paper.Frontier.ReceiptPreserveRead

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Restored23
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

/-- A real gate is needed at every used address, including all exceptions. -/
def received (e : j.Task) (hi : Time) (k : Bool) (ref : Ribbon.Ink)
    (test : ℕ → Prop) : Prop :=
  ∀ i lane, Post.uses j.s i lane → ∃ v, Gate j e.x (seedAt j.s e.u) hi i v ∧
    (test i → Post.digit j e.x i v k lane = ref i (Slot.box Slot.util lane))

def offTwo (e : j.Task) (hi : Time) (k : Bool) (ref : Ribbon.Ink) : Prop :=
  ∃ base : Fin 2 → ℕ, received e hi k ref (Preserve.away base)

def sent (e donor : j.Task) (hi : Time) (k : Bool) :=
  let scan := scanAt (Ribbon.receiver305 g) j donor.x donor.u
  received e hi k scan (fun _ => True) ∨
  (MailTime.Floor.renewed g j donor.x donor.u ∧ offTwo e hi k scan) ∨
  (∃ ref : Ribbon.Ink, Preserve.Exact (s:=j.s) (Ribbon.receiver305 g).scale ref ∧
    (∃ base, Preserve.readOff j.s base scan ref) ∧ offTwo e hi k ref)

def active (e : j.Task) (hi t : Time) (k : Bool) :=
  ∃ donor : j.Task, Ten.nearSide j.s.next.B e.x k donor.x ∧ t ∈ Set.Ico donor.u donor.v ∧
    sent e donor hi k ∧ tagged (Ribbon.receiver305 g) j e.x (seedAt j.s e.u) hi k
      (decide (donor.x = Ten.shift e.x k j.s.next.B ∧ j.U.L.fits (decoded j.r j.h e.x t) (decoded j.r j.h donor.x t)))

def blank (e : j.Task) (hi t : Time) (k : Bool) :=
  offTwo e hi k (fun _ _ => false) ∧
    ∀ o, Ten.nearSide j.s.next.B e.x k o →
      ∀ w, w ≤ t → t < w+Nineteen.lookback j.s → ¬cohort j.r j.h o w

def report (e : j.Task) (hi t : Time) (k : Bool) : Prop :=
  Alternating23.report e hi t k ∨ (soon g j e t ∧ (active e hi t k ∨ blank e hi t k))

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

theorem includes (old : Alternating23.caseAt e) : caseAt e := by
  obtain ⟨hi,a,b,c,d,k,span,ab,bc,cd,one,two,three,four⟩ := old
  exact ⟨hi,a,b,c,d,k,span,ab,bc,cd,.inl one,.inl two,.inl three,.inl four⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Restored23
