module

public import Delay22.Gap

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Delay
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
open Blank


theorem first (recent : ¬RecentStrike j e) (clean : ¬DryVacant j e) (dawn : ¬Dawn j e)
    (last : LastStamp j e.x c e.v) (owner : LastOwner (g:=g) j e.x x b e.v)
    (cb : c < b) :
    ∃ l h, FirstHigh j e.x c l h ∧ c+130*cycleCost j ≤ h ∧ h+2*halfRead j.s ≤ b := by
  have existsHit : ∃ X z, Hit j e.x c e.v X z := by
    by_contra absent
    exact clean ⟨c,last,fun X z hit => absent ⟨X,z,hit⟩⟩
  obtain ⟨X,z,hit⟩ := existsHit
  have near : b < z+2000000*j.s.high :=
    lt_of_not_ge fun early => recent ⟨c,X,z,x,b,last,Damage.cluster_of last hit,owner,early⟩
  obtain ⟨r,cr,gap,date⟩ := gap_before last owner cb
  have size := Span.wide j
  have pos := Damage.positive j.s
  have close : 16*r ≤ 16*z+halfRead j.s := by
    rify at size pos date near ⊢
    linarith only [size,pos,date,near]
  obtain ⟨l,h,high,low,stop⟩ := gap_high dawn last hit cr gap close
  refine ⟨l,h,high,low,?_⟩
  rify at stop date ⊢
  linarith only [stop,date]

/-- A single high pays the owner's delay. The subsequent exclusion
applies independently to every hit after this stamp. -/
theorem necessary (recent : ¬RecentStrike j e) (clean : ¬DryVacant j e)
    (pace : ¬Pace j e) (dawn : ¬Dawn j e) (onset : ¬Onset j e) : Delay j e := by
  intro c x b last owner cb
  obtain ⟨l,h,high,low,stop⟩ := first recent clean dawn last owner cb
  have paid := low.trans (le_self_add.trans stop)
  have slow : b+130*cycleCost j < e.v := lt_of_not_ge fun short => pace ⟨x,b,owner,short⟩
  have cap := upper j
  have window := last.recent
  have bound : e.v ≤ b+136*cycleCost j := by
    rify at cap paid window ⊢
    linarith only [cap,paid,window]
  have deadline : e.v ≤ b+j.s.next.high+3*cycleCost j := by
    rify at cap paid window ⊢
    linarith only [cap,paid,window]
  refine ⟨?_,paid,slow,bound,deadline,l,h,high,low,stop⟩
  intro X z hit
  have cluster := Damage.cluster_of last hit
  have near : b < z+2000000*j.s.high :=
    lt_of_not_ge fun early => recent ⟨c,X,z,x,b,last,cluster,owner,early⟩
  have short : e.v ≤ b+j.s.next.high+129*cycleCost j :=
    deadline.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  apply lt_of_not_ge
  intro close
  refine onset ⟨x,b,c,X,z,owner,.inl last.toRecentStamp,cb,cluster,near.le,close,short,?_⟩
  exact fun p bp seen => last.final p (cb.trans_le bp) seen.strict seen.stamp

end
end Gacs.Paper.Frontier.Cradle.Glass.Delay

namespace Gacs.Paper.Frontier.Cradle.Glass
open Nineteen Stage WorkBand.Cycle WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 6000

theorem delay_goal : DelayGoal := by
  intro g j init seen e ord old renewed fresh spent noEarly dry window fork exits barrier reset
    post recent cone blank native shoulder phase twin wake pace retire spring debit recall₀ dawn span onset
  exact Delay.necessary recent native pace dawn onset

theorem restore_delay : DelayRest → OnsetRest := by
  intro rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits barrier reset
    post recent cone blank native shoulder phase twin wake pace retire spring debit recall₀ dawn span onset
  exact rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits
    barrier reset post recent cone blank native shoulder phase twin wake pace retire spring debit recall₀ dawn span onset
    (Delay.necessary recent native pace dawn onset)

theorem delay_result : DelayCheck := ⟨delay_goal,restore_delay⟩

end
end Gacs.Paper.Frontier.Cradle.Glass
