module

public import Spring22.Stamp
public import Spring22.Admission

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Spring
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2300000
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


/-- A recovered cohort with one qualifying phase and no actual retirement
on the sweep forces a stamp at or after b. The lower date c is arbitrary. -/
theorem Route.sweep (route : Route j e c X z x b)
    (long : b+130*Blank.cycleCost j < e.v) (F : EdgeRead j e.x b z e.v s q n)
    (lo : q+1+6600000000*j.s.high ≤ a)
    (hi : a ≤ q+1+3000000000000*j.s.high)
    (first : ∀ v ∈ Set.Icc a (a+3*j.s.high), Nineteen.cohort j.r j.h e.x v)
    (no : ¬Phase.HoldTest.departure j e.x a (clockDate j.s a (sweepCost j.s+8)))
    (on : i < j.s.Q) (edge : 4*Phase.phase j (pitch j e.x i) a+8000000000048 ≤ j.s.Q) :
    ∃ p, b ≤ p ∧ RecentStamp j e.x p e.v := by
  have after : max b z ≤ q+1 := le_self_add.trans (F.stock.after.trans le_self_add)
  have ba : b ≤ a := (le_max_left _ _).trans (after.trans (le_self_add.trans lo))
  have fresh := route.recent.trans (add_le_add_left (le_self_add.trans route.gap) _)
  have reserve : z+6600000000*j.s.high ≤ a :=
    (add_le_add_left ((le_max_right _ _).trans after) _).trans lo
  have warm : z+40*j.s.high+10*j.s.high ≤ a := by
    rw [add_assoc,←add_mul]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans reserve
  have fee := hi.trans ((add_le_add_right
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans F.limit)
  have endAt := (sweepRoom fee).2
  obtain ⟨done,budget⟩ := horizon long
  refine phaseStamp route.owner fresh ba route.cluster.dry warm rfl (endAt.trans done.le)
    (endAt.trans budget) first no on edge ?_
  intro v date
  exact route.reserve v (reserve.trans date.1) (date.2.trans (endAt.trans done.le))

theorem impression (init : j.startBirth) (noPace : ¬Pace j e)
    (case₀ : Spring j e) : sealedRead (g:=g) j e := by
  intro scar fits
  obtain ⟨x,b,c,X,z,owner,cluster,floor,margin,recent,near,close,blank,no⟩ := case₀
  have route : Route j e c X z x b := ⟨init,floor,margin,recent,cluster,owner⟩
  by_cases any : ∃ i < j.s.Q, Stage.inside j.s i 1000000000000000 ∧
      j.cleanStrip e.x i 1000000000000000 c e.v
  case neg =>
    have shield := route.collar fits
    exfalso
    apply noEmpty (g:=g) (j:=j) (o:=e.x) (t:=e.v) (scar:=scar)
    intro d f away k
    exact (any ⟨_,Scalar.inside (Ribbon.receiver305 g).scale f k,shield.2 f away k⟩).elim
  obtain ⟨i,on,mid,safe⟩ := any
  have long : b+130*Blank.cycleCost j < e.v :=
    lt_of_not_ge fun short => noPace ⟨x,b,owner,short⟩
  have room : b+1210*halfRead j.s ≤ e.v :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans (horizon long).1.le
  obtain ⟨q,n,stock⟩ := route.pick close
  have none : ¬ExitIn j e.x (q+1) := fun h => no ⟨q,n,stock,.inl h⟩
  obtain ⟨s,F⟩ := stockAdmission init route.area (Route.now e) stock room none
  obtain ⟨a,lo,hi,first⟩ := F.window.cohort
  have endAt := le_self_add.trans hi
  obtain ⟨k,site,edge⟩ := route.edge near close mid safe on F lo endAt
    (first a ⟨le_rfl,le_self_add⟩)
  have live : ¬Phase.HoldTest.departure j e.x a (clockDate j.s a (sweepCost j.s+8)) :=
    fun gone => no ⟨q,n,stock,.inr ⟨a,lo,endAt,gone⟩⟩
  obtain ⟨p,after,stamp⟩ := route.sweep long F lo endAt first live site edge
  exact (blank p after stamp).elim

end
end Gacs.Paper.Frontier.Cradle.Glass.Spring

namespace Gacs.Paper.Frontier.Cradle.Glass
open Nineteen Stage WorkBand.Cycle WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 6000

theorem spring_print : SpringPrint := by
  intro g j init _ e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pace _ case₀
  exact Spring.impression init pace case₀

theorem restore_spring : SpringRest → BreakRest := by
  intro rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits barrier reset
    post recent cone blank native shoulder phase twin wake pace retire
  by_cases yes : Spring j e
  · exact spring_print g j init seen e ord old renewed fresh spent noEarly dry window fork exits
      barrier reset post recent cone blank native shoulder phase twin wake pace retire yes
  exact rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits
    barrier reset post recent cone blank native shoulder phase twin wake pace retire yes

theorem spring_result : SpringCheck := ⟨spring_print,restore_spring⟩

end
end Gacs.Paper.Frontier.Cradle.Glass
