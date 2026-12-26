module

public import Gacs.Paper.Time19.Wide
public import Gacs.Paper.Frontier.DuetGuardGoal

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

/-- A survivor in the wide band would be linked to the direct
strike, so it would have been removed with its island. -/
theorem wide : GuardGoal := by
  intro g j e wet
  suffices guard : Twenty.guarded j.r j.h e.x e.a true from
    ⟨guard,(Gated.exposure e guard).2.2⟩
  exact Time19.wideIsland j e wet.hit

/-- In the split case the same direct strike excludes any earlier
neighbourhood strike before this cutoff. -/
theorem prefixClean : PrefixGoal := by
  intro g j e wet b late z w margin hit
  obtain ⟨t,y,damage⟩ := wet.hit.1
  have bound := late t ⟨y,damage⟩
  have close := (abs_lt.mp ((wide e wet).2 y t damage z w hit).2).2
  rw [← NNReal.coe_lt_coe] at bound
  rw [← NNReal.coe_le_coe] at margin
  push_cast at margin bound
  linarith only [margin,bound,close]

#print axioms wide
#print axioms prefixClean

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

