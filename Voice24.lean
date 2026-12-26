module

public import Ports.Filled
public import Calm24
public import Told24
public import Steady24

/-! commonLatch, clear twin of `Ports.Voice.Airing.word` (CLAUDE_1's proof, unchanged but for the call): over
`AiringC`, with `told_calm` in place of `told`; the strike hypotheses `near hit` are gone. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical Control
noncomputable section
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon
open Stage Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter
open WorkBand.Cycle.Deposit (Airing AiringC)
variable {g : Goal} {j : MachineStage g} {e : j.Task} {k : Bool} {o y : ℤ} {c d s t T v₀ : Time} {lo hi : ℕ → Time}

/-- A colony which speaks has a current word. -/
theorem AiringC.word_calm (A : AiringC e o d t) (init : j.startBirth) (wide : Twenty.guarded j.r j.h e.x e.a true)
    (side : Ten.nearSide j.s.next.B e.x k o) :
    members j.r j.h o t ∧ ∃ f, currentWord j.r j.h o f t ∧ j.paints (decoded j.r j.h o t) (wordOf j o f) := by
  obtain ⟨x,here,gate⟩ := A.cell
  exact told_calm init wide A.calm side A.soon A.early A.room here gate

#print axioms AiringC.word_calm
end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
