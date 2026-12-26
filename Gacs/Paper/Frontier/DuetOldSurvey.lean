module

public import Gacs.Paper.Frontier.DuetSwept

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

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

/-- On an occupied previous read, the writer's entire Process run
is visible before the troublesome tail, irrespective of scratch. -/
theorem oldSurvey : OldSurvey := by
  intro g j e wet init s strike previous
  obtain ⟨w,z,l,start,dry⟩ := pairedSource e wet init s strike previous
  obtain ⟨p,b,eq,_,endBy,go⟩ := l.swept wet s start dry
  refine ⟨w,z,b,l,endBy,?_⟩
  have room := room_of_width j.s (Assembly.receiver.room g)
  have time : seedAt j.s w + j.s.high ≤ b :=
    (add_le_add le_rfl (by rw [two_mul];exact le_self_add)).trans
      ((seed_date start).le.trans go.1.1)
  have opening := (l.prev.2.1 _ (le_self_add.trans (seed_date start).le)
    (seed_date start).ge).2.opening
  rw [← eq] at opening ⊢
  exact Caller.Field.surveyed (Ribbon.receiver305 g) j
    (p.body (Gap15.affordable room) go.1.2).localize time go.2.2 opening room

#print axioms oldSurvey

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

