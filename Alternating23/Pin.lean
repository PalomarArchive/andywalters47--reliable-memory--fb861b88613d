module

public import OpenBand23.Pin

/-! Four actual reports use one final stretch and its one receiver bank.
Each report can have its own observation date. Equal dates are allowed. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Alternating23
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

def report (e : j.Task) (hi t : Time) (k : Bool) : Prop :=
  soon g j e t ∧ (OpenBand23.contact e hi t k ∨ silent e hi t k)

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

theorem includes {e : j.Task} (old : OpenBand23.caseAt e) : caseAt e := by
  obtain ⟨hi,t,span,time,sides⟩ := old
  exact ⟨hi,t,t,t,t,false,span,le_rfl,le_rfl,le_rfl,
    ⟨time,sides false⟩,⟨time,sides true⟩,⟨time,sides false⟩,⟨time,sides true⟩⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Alternating23
