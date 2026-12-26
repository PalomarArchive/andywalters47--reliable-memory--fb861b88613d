module

public import Spring22.Pick

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Crest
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



/-- The two blocked pairs cannot cover the two separated symbols 2 and 5
after symbol zero has been charged. Use bit zero of the free symbol. -/
theorem remote (route : Spring.Route j e c X z x b) :
    ∃ i < j.s.Q, Stage.inside j.s i 1000000000000000 ∧
      j.cleanStrip e.x i 1000000000000000 c e.v := by
  obtain ⟨scar,fits⟩ := fits_some (g:=g) e
  obtain ⟨edge,shield⟩ := route.collar fits
  let f : Scalar.Symbols j.s := ⟨if scar 1 ≤ 2 then 5 else 2, by split <;> omega⟩
  let k : Scalar.Bits j.s (Ribbon.receiver305 g).degree :=
    ⟨0,by unfold RS.width; positivity⟩
  have away : Twenty.outside scar f.val := by
    intro i
    have cases : i = 0 ∨ i = 1 := by omega
    change ¬(scar i ≤ (if scar 1 ≤ 2 then 5 else 2) ∧ (if scar 1 ≤ 2 then 5 else 2) < scar i+2)
    rcases cases with rfl|rfl <;> split <;> omega
  exact ⟨_,Scalar.inside (Ribbon.receiver305 g).scale f k,shield f away k⟩
end
end Gacs.Paper.Frontier.Cradle.Glass.Crest
