module

public import Blank22.Clock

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
open Recent

namespace Early
variable (route : Early j e c X z x b)
include route

theorem beforeStrike (strike : c+110*cycleCost j < z) (stop : z+1000*j.s.high ≤ e.v) :
    ∃ v u p, Post.Prefix j e.x c z v u p := by
  have pos := Damage.positive j.s
  have size := room j
  have price := reserveCost j
  obtain ⟨v,hv⟩ := exists_add_of_le (show 40400*j.s.high ≤ z by
    rify at strike pos size price ⊢;linarith only [strike,pos,size,price,NNReal.coe_nonneg c])
  rw [add_comm] at hv
  let u := v+400*j.s.high
  have low : c+101*cycleCost j ≤ v := by
    rify at strike pos size price hv ⊢;linarith only [strike,pos,size,price,hv]
  have pay : u+40000*j.s.high = z := by unfold u;rw [hv];ring
  have fee : u+31980*j.s.high+20*j.s.high ≤ z := by
    rw [←pay,add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have paid : u+31980*j.s.high ≤ e.v :=
    le_self_add.trans (fee.trans (le_self_add.trans stop))
  obtain ⟨p,ready,_,pv,window⟩ := route.window low (le_self_add.trans le_self_add) paid fee
  have start : c+2*j.s.high+2*j.s.high ≤ p := by
    unfold bandStart at ready
    rify at ready pos ⊢;linarith only [ready,pos,NNReal.coe_nonneg (attribSpan j.s)]
  refine ⟨v,u,p,le_add_self.trans (start.trans pv),?_,pay,?_,start,pv,window⟩
  · exact add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) pos) _
  refine le_trans ?_ (add_le_add_right (Impact.shortSpan j) _)
  rify at hv pos ⊢;linarith only [hv,pos]

end Early
end
end Gacs.Paper.Frontier.Cradle.Glass.Blank
