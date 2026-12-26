module

public import Blank22.Route

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Blank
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
structure Later (j : MachineStage g) (e : j.New) (c : Time) (X : ℤ)
    (z : Time) (x : ℤ) (b : Time) : Prop extends Blank.Route j e c X z x b where
  horizon : e.v ≤ z+100000000000000*j.s.high
  clock : e.v+600*halfRead j.s ≤ b+(j.s.compute:Time)*j.s.low

open Cone

namespace Later
variable (route : Later j e c X z x b)
include route

theorem deadline : e.v ≤ z+25*halfRead j.s := by
  have big := stockWidth j
  have wide : 4000000000000*j.s.high ≤ halfRead j.s := mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show 4000000000000 ≤ j.s.Q by omega)) zero_le
  have endAt := route.horizon
  rify at wide endAt ⊢;linarith only [wide,endAt]

theorem ownerCost : c+263*cycleCost j ≤ b := by
  have stop : e.v ≤ b+cycleCost j :=
    le_self_add.trans (route.clock.trans (add_le_add_right (clockCost j) _))
  rcases route.long stop with ⟨eq,lower⟩|lower
  · have pos := Damage.positive j.s
    have size := room j
    have fee := reserveCost j
    have endAt := route.owner.2.1
    have high := route.deadline
    rify at pos size fee lower endAt high eq ⊢
    linarith only [pos,size,fee,lower,endAt,high,eq]
  exact lower

theorem gap : c+600*halfRead j.s < b := by
  have pos := Damage.positive j.s
  have size := room j
  have fee := reserveCost j
  have long := route.ownerCost
  rify at pos size fee long ⊢;linarith only [pos,size,fee,long]

theorem late : c < b := le_self_add.trans_lt route.gap

end Later
end
end Gacs.Paper.Frontier.Cradle.Glass.Blank
