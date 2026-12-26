module

public import Ports.FarFresh
public import Ports.Dawn
public import Ports.Sent

/-! CLAUDE_1, 24 December 2026. §§19.5, 20.3. **The first word of every visible colony is a codeword**: in the first upper
dwell from the start, and later from the seal of a first capture beside a wide guard. The colony need not touch the
receiver. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open Splice Gap15 Seventeen.Locus Ribbon
open Stage Stage.Pending
open Damage Gacs.Paper.Frontier.Start.LiftSlot
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
variable {g : Goal} {j : MachineStage g}

/-- **Every first word is a codeword.** -/
theorem first_word (init : j.startBirth) (seen : MailTime.seen g j) : FirstWord g j := by
  intro q x y a v₀ scar wide hit near cov cap after soon fresh
  have bless (d : Bool) : Any.Solid (asleep j.s d : j.U.S) := fun gone => ((Frontier.idle j.s.next d).property gone).elim
  rcases lt_or_ge j.s.next.high q.u with late|early
  · obtain ⟨d,word⟩ := beside_letters init seen wide hit near cov cap after soon late fresh
    exact ⟨_,bless d,word⟩
  obtain ⟨one,half,nx⟩ := sizes j
  have dawn : Twenty.guarded j.r j.h x 0 true := by
    refine Curtain.moved_guard wide hit ?_ ?_
    · rify at after early one half nx ⊢; linarith only [after,early,one,half,nx]
    · rify at one half nx ⊢; linarith only [one,half,nx,NNReal.coe_nonneg v₀]
  obtain ⟨d,ink⟩ := (dawn_letters init dawn near cov cap after early).resolve_left fresh
  exact ⟨_,bless d,Any.Spells.ofRails ink⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.first_word
