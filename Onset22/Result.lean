module

public import Onset22.Stamp
public import Onset22.Early

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Onset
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



theorem passage (route : Shoulder.Route j e c X z x b) :
    Spring.Route j e c X z x b := by
  have gap := route.gap
  have width := Span.wide j
  have pos := Damage.positive j.s
  refine ⟨route.init,route.earlyFloor,?_,route.recent,route.cluster,route.owner⟩
  rify at gap width pos ⊢
  linarith only [gap,width,pos]

/-- The actual protected read in the Wake execution has a price
large enough to produce an earlier strict stamp. -/
theorem guarded (route : Shoulder.Route j e c X z x b)
    (near : b ≤ z+2000000*j.s.high) (close : 16*z ≤ 16*b+halfRead j.s)
    (short : e.v ≤ b+j.s.next.high+129*Blank.cycleCost j)
    (blank : ∀ p, b ≤ p → ¬RecentStamp j e.x p e.v) : Wake.Guard j e c b := by
  intro a w f k i y d date _ site inside safe ed s t lo stop _ read mem live endAt _
  have done := read.before.le.trans stop
  have fee := Wake.price route ed date near site inside safe lo done mem live endAt
  have hot : Wake.scale j.s ≤ 4*Phase.phase j y s :=
    Wake.hot (Stage.Pending.room_of_width j.s (Assembly.receiver.room g)) live endAt
  have span := delayed lo fee
  have bill := Pace.account route ed date near site inside safe
  have r := passage route
  obtain ⟨q,n,chosen⟩ := r.pick close
  have seen := cold r chosen near close site inside safe (span.trans done)
  have strip : Strip j e b z q := ⟨route.init,route.cluster.dry,chosen.after,chosen.stop⟩
  have stock : q ≤ b+7000*halfRead j.s :=
    chosen.before.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  obtain ⟨p,after,stamp⟩ := strip.stamp r seen short stock bill site span done mem hot
  exact blank p after stamp

theorem impression (init : j.startBirth) (source : ResetSource j e.x)
    (noTwin : ¬Twin j e) (case₀ : Onset j e) : sealedRead (g:=g) j e := by
  obtain ⟨x,b,c,X,z,owner,prior,lt,cluster,near,close,short,blank⟩ := case₀
  have route : Shoulder.Route j e c X z x b := ⟨init,prior,cluster,owner,lt⟩
  have room : b+1300*halfRead j.s ≤ e.v :=
    (lt_of_not_ge fun short => noTwin ⟨x,b,owner,short⟩).le
  exact Wake.execute route near source room (guarded route near close short blank)

end
end Gacs.Paper.Frontier.Cradle.Glass.Onset

namespace Gacs.Paper.Frontier.Cradle.Glass
open Nineteen Stage WorkBand.Cycle WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 6000

theorem onset_print : OnsetPrint := by
  intro g j init seen e ord old renewed fresh spent noEarly dry window fork exits barrier reset
    post recent cone blank native shoulder phase twin wake pace retire spring debit recall₀ dawn span case₀
  exact Onset.impression init reset.1 twin case₀

theorem restore_onset : OnsetRest → SpanRest := by
  intro rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits barrier reset
    post recent cone blank native shoulder phase twin wake pace retire spring debit recall₀ dawn span
  by_cases yes : Onset j e
  · exact Onset.impression init reset.1 twin yes
  exact rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits
    barrier reset post recent cone blank native shoulder phase twin wake pace retire spring debit recall₀ dawn span yes

theorem onset_result : OnsetCheck := ⟨onset_print,restore_onset⟩

end
end Gacs.Paper.Frontier.Cradle.Glass
