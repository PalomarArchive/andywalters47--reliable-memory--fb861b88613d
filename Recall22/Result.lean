module

public import Recall22.Count

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Recall
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


variable {e : j.New} {d s : Time} {scar : Fin 2 → ℕ}
open Stage.Doom

open Shoulder (Pick)
open Spine.Passage.Chain


/-- The last stamp may carry a vacant word. The retirement and
the physical reverse alternatives keep their actual dates. -/
theorem charges (init : j.startBirth) (spent : SpentAfter j e.x e.v)
    (last : LastStamp j e.x c e.v) (hit : Hit j e.x c e.v X h)
    (cr : c ≤ r) (gap : GapDates j e.x r e.v) (close : 16*r ≤ 16*h+halfRead j.s) :
    RetirementHit j e.x c r e.v ∨
    MarkedReverse j e.x (max c (h-40*j.s.high)) (max r h+60000000*j.s.high) := by
  by_cases retire : RetirementHit j e.x c r e.v
  · exact .inl retire
  right
  by_contra no
  exact Schedule.exhausted (j:=j) (e:=e) (c:=c) (X:=X) (h:=h) (r:=r)
    (z:=max c (h-40*j.s.high)) (w:=max r h+60000000*j.s.high)
    ⟨init,spent,last,hit,cr,gap,close,retire,no,rfl,rfl⟩

theorem impression (init : j.startBirth) (spent : SpentAfter j e.x e.v)
    (case₀ : Recall j e) : sealedRead (g:=g) j e := by
  obtain ⟨c,X,h,r,last,hit,cr,gap,close,retire,no⟩ := case₀
  exact (no ((charges init spent last hit cr gap close).resolve_left retire)).elim

end
end Gacs.Paper.Frontier.Cradle.Glass.Recall

namespace Gacs.Paper.Frontier.Cradle.Glass
open Nineteen Stage WorkBand.Cycle WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 6000

theorem recall_print : RecallPrint := by
  intro g j init _ e _ _ _ _ spent _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ case₀
  exact Recall.impression init spent case₀

theorem restore_recall : RecallRest → DebitRest := by
  intro rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits barrier reset
    post recent cone blank native shoulder phase twin wake pace retire spring debit
  by_cases yes : Recall j e
  · exact recall_print g j init seen e ord old renewed fresh spent noEarly dry window fork exits
      barrier reset post recent cone blank native shoulder phase twin wake pace retire spring debit yes
  exact rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits
    barrier reset post recent cone blank native shoulder phase twin wake pace retire spring debit yes

theorem recall_result : RecallCheck := ⟨recall_print,restore_recall⟩

end
end Gacs.Paper.Frontier.Cradle.Glass
