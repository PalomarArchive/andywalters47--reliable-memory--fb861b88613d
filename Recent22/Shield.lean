module

public import Recent22.Route

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Recent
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

def Shield (j : MachineStage g) (o : ℤ) (c t : Time) (scar : Fin 2 → ℕ) : Prop :=
  scar 0 = 0 ∧ ∀ f : Scalar.Symbols j.s, Twenty.outside scar f.val →
    ∀ k : Scalar.Bits j.s (Ribbon.receiver305 g).degree,
      let i := Caller.offset j.s f k
      Stage.inside j.s i 1000000000000000 ∧ j.cleanStrip o i 1000000000000000 c t

theorem Route.collar (route : Route j e c X z x b) (fits : Fits (g:=g) j e scar) :
    Shield j e.x c e.v scar :=
  fits c route.last.recent

theorem Shield.small (shield : Shield j o c t scar) : Post.Collar j o c t scar := by
  refine ⟨shield.1,?_⟩
  intro f away k
  obtain ⟨mid,safe⟩ := shield.2 f away k
  have radius : Curtain.radius = 1000000063 := rfl
  constructor
  · unfold Stage.inside at mid ⊢;omega
  intro n near
  exact safe n (by unfold Stage.around at near ⊢;omega)

theorem shifted {l : ℕ} (mid : Stage.inside j.s i 1000000000000000)
    (safe : j.cleanStrip o i 1000000000000000 c t)
    (near : |(l:ℤ)-i| ≤ 700) (start : c ≤ a) :
    Seventeen.Locus.Column j.A (pitch j o l) (a+2*j.s.high) t ∧
      ∀ u ∈ Set.Icc (a+2*j.s.high) t, viewed j.A (pitch j o l) u := by
  rw [abs_le] at near
  have rad : Curtain.radius = 1000000063 := rfl
  have inside : Stage.inside j.s l Curtain.radius := by unfold Stage.inside at mid ⊢;omega
  refine Post.collarColumn inside ?_ (add_le_add_left start _) le_rfl
  intro k around
  exact safe k (by unfold Stage.around at around ⊢;omega)

end
end Gacs.Paper.Frontier.Cradle.Glass.Recent
