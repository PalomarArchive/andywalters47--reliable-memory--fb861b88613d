module

public import Gacs.Paper.Frontier.DuetBirthDemandGoal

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

open Stage.Doom
variable {a b c w z : Time}

/-- A previous structural commitment forces exact agreement
with a physical codeword at every unmasked digit. -/
theorem existing : Existing := by
  intro g j e wet init s strike prev
  have cap := Post.firstCut (Ribbon.receiver305 g) j e (Assembly.receiver.room g) init
  obtain ⟨w,z,b,h⟩ := findCut e wet init s strike prev
  have alive := stays e h cap
  obtain ⟨scar,shield,trace⟩ := transfer e h cap alive s
  exact ⟨scar,shield,lateWriter e init (written e h alive scar) trace⟩

theorem fromBirth (paid : BirthDemand) (digits : BirthDigits) : Predecessor := by
  intro g j e wet init s strike
  by_cases prior : Prior e
  · exact existing g e wet init s strike prior
  exact digits g e wet init s strike prior (paid g e wet init s strike prior)

#print axioms existing
#print axioms fromBirth

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

