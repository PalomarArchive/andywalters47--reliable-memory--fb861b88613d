module

public import Cross22.Pick
public import Cross22.Visit

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Cross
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


open Shoulder (Pick)
open Cradle.Glass.Reach (Before StockEnd)

/-- Split at the actual first grid point of the selected spent suffix.
On the cold branch use the Onset strip, on the hot branch the earlier
observations transported through the strike. -/
theorem guarded (route : Shoulder.Route j e c X z x b)
    (bz : b ≤ z) (cost : 16*b+halfRead j.s < 16*z) (soon : z < b+5000*halfRead j.s)
    (short : e.v ≤ b+j.s.next.high+129*Blank.cycleCost j)
    (blank : ∀ p, b ≤ p → ¬RecentStamp j e.x p e.v) : Wake.Guard j e c b := by
  intro a w f k i y d date _ site inside safe ed s t lo stop _ read mem live endAt _
  have near : b ≤ z+2000000*j.s.high := bz.trans le_self_add
  have done := read.before.le.trans stop
  have fee := Wake.price route ed date near site inside safe lo done mem live endAt
  have hot : Wake.scale j.s ≤ 4*Phase.phase j y s :=
    Wake.hot (Stage.Pending.room_of_width j.s (Assembly.receiver.room g)) live endAt
  have span := Onset.delayed lo fee
  have r := Onset.passage route
  obtain ⟨q,n,chosen⟩ := pick r bz
  by_cases warm : Onset.fullHeat j e.x ⌈Onset.start j q⌉₊
  · obtain ⟨first,last,finish⟩ := hotDates r chosen soon (span.trans done) warm
    obtain ⟨p,after,stamp⟩ := from_hot r cost soon first last finish warm
    exact blank p after stamp
  have bill := Pace.account route ed date near site inside safe
  have strip : Onset.Strip j e b z q := by
    refine ⟨route.init,route.cluster.dry,?_,chosen.stop⟩
    simpa only [max_eq_right bz,max_self] using chosen.after
  have stock : q ≤ b+7000*halfRead j.s := by
    have cap := chosen.before
    rify at cap soon ⊢
    linarith only [cap,soon,NNReal.coe_nonneg (halfRead j.s)]
  obtain ⟨p,after,stamp⟩ := strip.stamp r warm short stock bill site span done mem hot
  exact blank p after stamp

theorem impression (init : j.startBirth) (source : ResetSource j e.x)
    (noTwin : ¬Twin j e) (case₀ : Cross j e) : sealedRead (g:=g) j e := by
  obtain ⟨x,b,c,X,z,owner,prior,lt,cluster,cost,soon,short,blank⟩ := case₀
  have route : Shoulder.Route j e c X z x b := ⟨init,prior,cluster,owner,lt⟩
  have bz : b ≤ z := by
    rify at cost ⊢
    linarith only [cost,NNReal.coe_nonneg (halfRead j.s)]
  have room : b+1300*halfRead j.s ≤ e.v :=
    (lt_of_not_ge fun short => noTwin ⟨x,b,owner,short⟩).le
  exact Wake.execute route (bz.trans le_self_add) source room (guarded route bz cost soon short blank)

/-- At the new residual, any actual last stamp is at or after the
owner. This conclusion is derived from the inherited tests. -/
theorem ownerBefore (init : j.startBirth) (native : ¬DryVacant j e)
    (delay : Delay j e) (reach : ¬Reach j e) (cross : ¬Cross j e)
    (last : LastStamp j e.x c e.v) (owner : LastOwner (g:=g) j e.x x b e.v) : b ≤ c := by
  by_contra! cb
  obtain ⟨late,_,_,_,deadline,_⟩ := delay c x b last owner cb
  have existsHit : ∃ X z, Hit j e.x c e.v X z := by
    by_contra absent
    exact native ⟨c,last,fun X z hit => absent ⟨X,z,hit⟩⟩
  obtain ⟨X,z,hit⟩ := existsHit
  have cluster := Damage.cluster_of last hit
  have blank (p : Time) (bp : b ≤ p) (seen : RecentStamp j e.x p e.v) : False :=
    last.final p (cb.trans_le bp) seen.strict seen.stamp
  rcases le_or_gt (b+5000*halfRead j.s) z with far|soon
  · have route : Shoulder.Route j e c X z x b := ⟨init,.inl last.toRecentStamp,cluster,owner,cb⟩
    have r := Onset.passage route
    exact reach ⟨x,b,c,X,z,owner,cluster,r.earlyFloor,r.gap,r.recent,far,blank⟩
  have short : e.v ≤ b+j.s.next.high+129*Blank.cycleCost j :=
    deadline.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  exact cross ⟨x,b,c,X,z,owner,.inl last.toRecentStamp,cb,cluster,late X z hit,soon,short,blank⟩

end
end Gacs.Paper.Frontier.Cradle.Glass.Cross

namespace Gacs.Paper.Frontier.Cradle.Glass
open Nineteen Stage WorkBand.Cycle WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 6000

theorem cross_print : CrossPrint := by
  intro g j init seen e ord old renewed fresh spent noEarly dry window fork exits barrier reset
    post recent cone blank native shoulder phase twin wake pace retire spring debit recall₀ dawn span onset delay reach case₀
  exact Cross.impression init reset.1 twin case₀

theorem restore_cross : CrossRest → ReachRest := by
  intro rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits barrier reset
    post recent cone blank native shoulder phase twin wake pace retire spring debit recall₀ dawn span onset delay reach
  by_cases yes : Cross j e
  · exact Cross.impression init reset.1 twin yes
  exact rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits
    barrier reset post recent cone blank native shoulder phase twin wake pace retire spring debit recall₀ dawn span onset delay reach yes

theorem cross_result : CrossCheck := ⟨cross_print,restore_cross⟩

end
end Gacs.Paper.Frontier.Cradle.Glass
