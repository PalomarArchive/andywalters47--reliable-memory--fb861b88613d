module

public import Dawn22.Pin
public import Dawn22.Zero

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Dawn
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open WorkBand.Cycle WorkBand.Cycle.Shelter.Duet.FirstInk
open Stage Damage
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 6000

variable {g : Goal} {j : MachineStage g} {e : j.New} {o x X : ℤ} {c h r u v : Time}

theorem actual (read : PhysicalRead j.A x u v)
    (old : member j.A x u) (new : member j.A x v)
    (zero : (j.data x u).core.val.age.val = 0) : (j.data x v).core.val.doomed = false :=
  step (i:=j.readControl x u) (d:=j.data x v)
    (j.physical (atTime j.h u) x (j.h x v) read.called) old new zero

/-- The write itself rules out both timing alternatives. A signed
backward clock crossing is still allowed. -/
theorem no_reverse (j : MachineStage g) (o : ℤ) (z w : Time) : ¬MarkedReverse j o z w := by
  rintro ⟨i,_,u,v,read,_,old,new,_,marked,rev,_⟩
  exact Bool.false_ne_true ((actual read old.2 new.2 rev.1).symm.trans marked)

/-- Both occupied and vacant stamped gaps now require genuine retirement. -/
theorem retirement (init : j.startBirth) (spent : SpentAfter j e.x e.v)
    (last : LastStamp j e.x c e.v) (hit : Hit j e.x c e.v X h)
    (cr : c ≤ r) (gap : GapDates j e.x r e.v) (close : 16*r ≤ 16*h+halfRead j.s) :
    RetirementHit j e.x c r e.v :=
  (Recall.charges init spent last hit cr gap close).resolve_right (no_reverse j e.x _ _)

theorem impression (init : j.startBirth) (spent : SpentAfter j e.x e.v)
    (case₀ : Dawn j e) : sealedRead (g:=g) j e := by
  obtain ⟨c,X,h,r,last,hit,cr,gap,close,no⟩ := case₀
  exact (no (retirement init spent last hit cr gap close)).elim

end
end Gacs.Paper.Frontier.Cradle.Glass.Dawn

namespace Gacs.Paper.Frontier.Cradle.Glass
open Nineteen Stage WorkBand.Cycle WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 6000

theorem dawn_print : DawnPrint := by
  intro g j init _ e _ _ _ _ spent _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ case₀
  exact Dawn.impression init spent case₀

theorem restore_dawn : DawnRest → RecallRest := by
  intro rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits barrier reset
    post recent cone blank native shoulder phase twin wake pace retire spring debit recall₀
  by_cases yes : Dawn j e
  · exact dawn_print g j init seen e ord old renewed fresh spent noEarly dry window fork exits
      barrier reset post recent cone blank native shoulder phase twin wake pace retire spring debit recall₀ yes
  exact rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits
    barrier reset post recent cone blank native shoulder phase twin wake pace retire spring debit recall₀ yes

theorem dawn_result : DawnCheck := ⟨dawn_print,restore_dawn⟩

end
end Gacs.Paper.Frontier.Cradle.Glass
