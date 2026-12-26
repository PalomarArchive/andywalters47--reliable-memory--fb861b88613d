module

public import Reach22.Settle
public import Reach22.Walk

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Reach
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

open Spine Spine.Passage Spine.Passage.Chain

variable {E : Time} {D : Bool} {m : ℕ}


/-- Reconstruct a settled reading before the strike, using only
individual observations from the final physical cohort. -/
theorem prior (route : Spring.Route j e c X z x b)
    (far : b+5000*halfRead j.s ≤ z) (long : b+130*Blank.cycleCost j < e.v) :
    ∃ p, b ≤ p ∧ RecentStamp j e.x p e.v := by
  let E := b+3000*halfRead j.s
  have size := Span.wide j
  have fee := Blank.reserveCost j
  have pos := Damage.positive j.s
  have f : Before j e c X z x b E := by
    refine ⟨route,?_,?_,?_⟩
    · unfold E
      rify at size fee pos long ⊢
      linarith only [size,fee,pos,long]
    · unfold E
      rify at size pos far ⊢
      linarith only [size,pos,far]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  obtain ⟨q,n,pick,endAt⟩ := f.pick
  have enough : b+1202*halfRead j.s ≤ E :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have space : q+1+14000000000000*j.s.high ≤ E := by
    have one := Shoulder.unit j
    unfold E
    rify at one endAt size pos ⊢
    linarith only [one,endAt,size,pos]
  exact f.stamp pick
    ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans space)
    (f.sightings pick far enough space)

theorem impression (init : j.startBirth) (pace : ¬Pace j e) (case₀ : Reach j e) :
    sealedRead (g:=g) j e := by
  obtain ⟨x,b,c,X,z,owner,cluster,floor,margin,recent,far,no⟩ := case₀
  have route : Spring.Route j e c X z x b := ⟨init,floor,margin,recent,cluster,owner⟩
  have long : b+130*Blank.cycleCost j < e.v :=
    lt_of_not_ge fun short => pace ⟨x,b,owner,short⟩
  obtain ⟨p,bp,seen⟩ := prior route far long
  exact (no p bp seen).elim

end
end Gacs.Paper.Frontier.Cradle.Glass.Reach

namespace Gacs.Paper.Frontier.Cradle.Glass
open Nineteen Stage WorkBand.Cycle WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 6000

theorem reach_print : ReachPrint := by
  intro g j init seen e ord old renewed fresh spent noEarly dry window fork exits barrier reset
    post recent cone blank native shoulder phase twin wake pace retire spring debit recall₀ dawn span onset delay case₀
  exact Reach.impression init pace case₀

theorem restore_reach : ReachRest → DelayRest := by
  intro rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits barrier reset
    post recent cone blank native shoulder phase twin wake pace retire spring debit recall₀ dawn span onset delay
  by_cases yes : Reach j e
  · exact Reach.impression init pace yes
  exact rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits
    barrier reset post recent cone blank native shoulder phase twin wake pace retire spring debit recall₀ dawn span onset delay yes

theorem reach_result : ReachCheck := ⟨reach_print,restore_reach⟩

end
end Gacs.Paper.Frontier.Cradle.Glass
