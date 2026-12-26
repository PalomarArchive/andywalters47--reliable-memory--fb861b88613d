module

public import Wait.Turned
public import Wait.Intact

/-! CLAUDE_1, 23 December 2026. §§17.5, 19.5. A row that turns over without any strike. If it was near its cut at one
date and is well past it at a later one, then its new word was captured in between. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon
open Stage Stage.Pending
open Damage
open Cradle.Glass.Onset (fullHeat bulk grid heated)
variable {g : Goal} {j : MachineStage g} {o : ℤ} {d w E A : Time} {M : ℕ}

theorem Strip.turned_dry (f : Strip j o d w E) (early : w+20000000000*j.s.high ≤ (M:Time))
    (MA : (M:Time) ≤ A) (done : A ≤ E) (row : members j.r j.h o M)
    (old : j.s.U ≤ (stateRow j.r j.h o M (j.s.Q/2)).age.val+4003*j.s.Q)
    (last : cohort j.r j.h o A) (far : Far j o A) (near : A+j.s.high ≤ (M:Time)+j.s.next.high) :
    ∃ c, (M:Time) ≤ c+j.s.high ∧ c ≤ A ∧ captures j.r j.h o c := by
  have wide := Debit.broadWidth j
  have big := large j
  have warm := far.peak.heat
  have mem : members j.r j.h o A := one_period last warm
  have ink : Dusk.Bulk j.s 1000 := by unfold Dusk.Bulk; omega
  have young : (stateRow j.r j.h o A (j.s.Q/2)).age.val+100000000000*j.s.Q < j.s.U := by
    have := pitch_distance (n:=j.s.Q) mem.2.1 (bulk ink).site _ (by omega : j.s.Q/2 < j.s.Q)
      (by omega) (by omega)
    have top := (far 1000 ink).2.2
    change (stateRow j.r j.h o A 1000).age.val+_ ≤ _ at top
    omega
  rcases f.turned_before early MA done row old mem young near with h|⟨z,i,_,_,_,_,inside,low⟩
  · exact h
  exfalso
  have top := (far i inside).2.1
  unfold Pace.threshold at top
  omega

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.Strip.turned_dry
