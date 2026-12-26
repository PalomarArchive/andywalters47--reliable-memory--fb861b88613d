module

public import Pace22.End
public import Pace22.Book

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Pace
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage

variable {g : Goal} {j : MachineStage g} {o x y X : ℤ} {a b t v u h r l z c : Time}
    {i m n k q D : ℕ} {e : j.New}

variable {w s p : Time}

/-- All owners in the 130-cycle horizon, whether or not a stamp
preceded the arrival of the first member. -/
theorem impression (init : j.startBirth) (source : ResetSource j e.x)
    (noRecent : ¬RecentStrike j e) (noBook : ¬BlankBook j e)
    (noVac : ¬DryVacant j e) (noTwin : ¬Twin j e)
    (case₀ : Pace j e) : sealedRead (g:=g) j e := by
  obtain ⟨x,b,owner,time⟩ := case₀
  have room : b+1300*halfRead j.s ≤ e.v :=
    (lt_of_not_ge fun short => noTwin ⟨x,b,owner,short⟩).le
  obtain ⟨_,past,X,z,cluster,_,near⟩ := window e noRecent noBook noVac owner time
  have route := Wake.bookRoute init owner past cluster
  exact Wake.execute route near.le source room (guarded route near.le time)

end
end Gacs.Paper.Frontier.Cradle.Glass.Pace

namespace Gacs.Paper.Frontier.Cradle.Glass
open Nineteen Stage WorkBand.Cycle WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 6000

theorem pace_print : PacePrint := by
  intro g j init _ e _ _ _ _ _ _ _ _ _ _ _ reset _ recent _ blank native _ _ twin _ case₀
  exact Pace.impression init reset.1 recent blank native twin case₀

theorem restore_pace : PaceRest → WakeRest := by
  intro rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits barrier reset
    post recent cone blank native shoulder phase twin wake
  by_cases yes : Pace j e
  · exact pace_print g j init seen e ord old renewed fresh spent noEarly dry window fork exits
      barrier reset post recent cone blank native shoulder phase twin wake yes
  exact rest g j init seen e ord old renewed fresh spent noEarly dry window fork exits
    barrier reset post recent cone blank native shoulder phase twin wake yes

theorem pace_result : PaceCheck := ⟨pace_print,restore_pace⟩

end
end Gacs.Paper.Frontier.Cradle.Glass
