module

public import Crest23.Result
public import Survey23.Pin
public import Survey23.FlagOwner
public import Survey23.SurveyStamp
public import Survey23.Spend
public import Survey23.Sight
public import Survey23.Choose

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gap15 Seventeen.Locus
open Stage WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 6000

/-- All earlier slots at a dry sender, from an actual member on the last row.
No flag is needed for the observation estimate once the slot dates are given. -/
theorem Home.slot {g : Goal} {j : MachineStage g} {o X x : ℤ} {d b T r : Time}
    (init : j.startBirth) (dry : j.clearBand o d T)
    (terminal : belonging j.A o x T) (owner : LastOwner (g:=g) j o X b T)
    (start : d+10*j.s.high+1202*halfRead j.s ≤ r) (early : b+1202*halfRead j.s ≤ r)
    (long : r+11000000000*halfRead j.s ≤ T) :
    ∃ h ∈ Set.Icc r (r+12000000000000*j.s.high), candidate j.r j.h o h ∧
      ∀ v ∈ Set.Icc (h-900000000000*j.s.high) h, cohort j.r j.h o v := by
  have warm := le_self_add.trans start
  have spent : Spent (g:=g) j o r T := by
    intro t date y base old
    exact Home.noLate terminal owner dry (m:=15000000*j.s.Q) (by omega)
      (early.trans date.1) (start.trans date.1) date.2 date.2 base old
  exact Home.choose init dry warm spent (Home.observe init dry warm spent terminal long) long

/-- A live permission gives the owner date, every observation slot, and
an actual linked capture whenever the additional date inequality holds. -/
theorem survey_case : SurveyCase := by
  intro g j init _ e _ _ _ D x X b d T o _ terminal flag dry modern owner
  have old := FlagOwner.old_owner j dry modern owner terminal flag
  have slot := fun r => Home.slot (r:=r) init dry terminal owner
  refine ⟨old,slot,?_⟩
  intro long E endAt
  have report : Recent.SurveyAt (g:=g) j o b d T := by
    refine ⟨old,?_⟩
    intro r start early cost
    obtain ⟨h,period,hit,_⟩ := slot r start early cost
    exact ⟨h,period,hit⟩
  exact Recent.dataStamp init dry owner modern long report endAt

theorem origin_of_survey_rest (rest : SurveyRest) :
    ∀ g (j : MachineStage g), j.startBirth → MailTime.seen g j →
      ∀ e : j.New, Newborn.originAt j e :=
  origin_of_owner_rest (restore_survey survey_case rest)

end
end Gacs.Paper.Frontier.Cradle.Glass
