module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetImpactBroad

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

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

variable {y : ℤ} {l : Fin 3}

namespace FirstInk
variable {x X : ℤ} {p q : Time} {n : ℕ}

open Ridge Ridge.Barrier
variable {O : ℤ} {D : Bool}


open Stage.RecoveryWindow


open Spread
variable {m : ℕ} {dir : Bool}


namespace Impact
open Seventeen.Locus
variable {O : ℤ} {D : Bool}

/-- All writes in the actual distance-paid interval are safe.
A single physical age bound outside that interval remains. -/
theorem distant : Distant := by
  intro remote
  apply Spine.Passage.Chain.connected
  intro g j o y t z _ _ init _ eval birth cap _ hit _
  obtain ⟨m,wide⟩ := chooseWide birth
  have mask := wide.1
  obtain ⟨q,i,n,peak⟩ := last init birth.near cap.1 hit
  obtain ⟨a,w,d,P⟩ := ballot init birth.near cap.1 hit peak
  have code := printed mask init birth.near hit peak.date P
  refine ⟨inkAt j o w,m,?_⟩
  intro f away k h
  obtain ⟨mid,dry⟩ := wide.2 f away k
  have site : h < j.s.Q := by unfold Stage.inside at mid;unfold h;omega
  refine (localHold (P.edition mask peak cap.1 f away k) (P.seed site) ?_ _).trans (code f away k)
  rcases P.gap with later|first
  · intro v date sw p start read lag member
    by_cases far : z+100000000000000*j.s.high < p ∨ w+(j.s.compute:Time)*j.s.low ≤ p
    · exact remote wide init eval birth cap hit peak P code later f away k v date sw p start
        read lag far member
    push Not at far
    exact broadYoung P birth.near hit mid dry (by unfold Stage.around;omega) start
      (read.before.le.trans date.2) far.1 far.2 member
  exact beforeDeadline earlier mask init eval birth cap hit peak P code first f away k
end Impact


end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

