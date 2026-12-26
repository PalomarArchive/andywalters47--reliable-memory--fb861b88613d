module

public import Wake22.Letters

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Wake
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
open Shoulder (digit)

/-- Keep the earlier recent stamp as the start of the paid strip.
    The actual last stamp is used to find the damage, then forgotten. -/
theorem priorRoute (init : j.startBirth) (noRecent : ¬RecentStrike j e)
    (noVac : ¬DryVacant j e) (owner : LastOwner (g:=g) j e.x x b e.v)
    (prev : RecentStamp j e.x c e.v) (before : c < b) :
    ∃ X z, Shoulder.Route j e c X z x b ∧ b < z+2000000*j.s.high := by
  obtain ⟨u,cu,uv,past,last⟩ := j.latest_before prev.stamp prev.strict
  have old : LastStamp j e.x u e.v :=
    ⟨⟨past,uv,prev.recent.trans (add_le_add_left cu _)⟩,last⟩
  have found : ∃ X z, Damage.Hit j e.x u e.v X z := by
    by_contra missing
    exact noVac ⟨u,old,fun X z hit => missing ⟨X,z,hit⟩⟩
  obtain ⟨X,z,h⟩ := found
  have after : b < z+2000000*j.s.high :=
    lt_of_not_ge fun early => noRecent ⟨u,X,z,x,b,old,Damage.cluster_of old h,owner,early⟩
  have hit : Damage.Hit j e.x c e.v X z := ⟨h.1,cu.trans_lt h.2.1,h.2.2⟩
  exact ⟨X,z,⟨init,.inl prev,Blank.cluster_of (e:=e) prev.recent hit,owner,before⟩,after⟩

theorem bookRoute (init : j.startBirth) (owner : LastOwner (g:=g) j e.x x b e.v)
    (past : bookStart j e.v+132*Blank.cycleCost j ≤ b)
    (cluster : Damage.Cluster j e.x (bookStart j e.v) e.v X z) :
    Shoulder.Route j e (bookStart j e.v) X z x b := by
  have late : bookStart j e.v < b := by
    have pos := Damage.positive j.s
    have size := Blank.room j
    have budget := Blank.reserveCost j
    rify at past pos size budget ⊢
    linarith only [past,pos,size,budget]
  exact ⟨init,.inr ⟨rfl,past⟩,cluster,owner,late⟩

theorem impression (init : j.startBirth) (source : ResetSource j e.x)
    (noRecent : ¬RecentStrike j e) (noBook : ¬BlankBook j e)
    (noVac : ¬DryVacant j e) (noTwin : ¬Twin j e)
    (case₀ : Wake j e) : sealedRead (g:=g) j e := by
  obtain ⟨x,b,c,owner,prior,no⟩ := case₀
  have room : b+1300*halfRead j.s ≤ e.v :=
    (lt_of_not_ge fun short => noTwin ⟨x,b,owner,short⟩).le
  have found : ∃ X z, Shoulder.Route j e c X z x b ∧ b < z+2000000*j.s.high := by
    rcases prior with ⟨time,rfl⟩|⟨recent,late⟩
    · obtain ⟨_,past,X,z,cluster,_,near⟩ := Twin.window e noRecent noBook noVac owner time
      have reserve := (add_le_add_right (mul_le_mul_of_nonneg_right
        (by norm_num : (132:Time) ≤ 263) zero_le) _).trans past
      exact ⟨X,z,bookRoute init owner reserve cluster,near⟩
    exact priorRoute init noRecent noVac owner recent late
  obtain ⟨X,z,route,near⟩ := found
  exact execute route near.le source room (guarded route near.le no)

end
end Gacs.Paper.Frontier.Cradle.Glass.Wake

namespace Gacs.Paper.Frontier.Cradle.Glass
open Nineteen Stage WorkBand.Cycle WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 6000

theorem wake_print : WakePrint := by
  intro g j init _ e _ _ _ _ _ _ _ _ _ _ _ reset _ recent _ blank native _ _ twin case₀
  exact Wake.impression init reset.1 recent blank native twin case₀

theorem restore_wake : WakeRest → TwinRest := by
  intro rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits barrier reset
    post recent cone blank native shoulder phase twin
  by_cases yes : Wake j e
  · exact wake_print g j init seen e ord old renewed fresh spent noEarly dry window fork exits
      barrier reset post recent cone blank native shoulder phase twin yes
  exact rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits
    barrier reset post recent cone blank native shoulder phase twin yes

theorem wake_result : WakeCheck := ⟨wake_print,restore_wake⟩

end
end Gacs.Paper.Frontier.Cradle.Glass
