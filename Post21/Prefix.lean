module

public import Post21.Pivot
public import Spent21.Source

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Post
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
open Live.Desk Stage.Doom WorkBand.Loading WorkBand.Loading.Adj Stage.RecoveryWindow Spread Impact
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c : Time} {l : Fin 3} {m : ℕ} {dye : Bool}


variable {e : j.New} {d : Time} {scar : Fin 2 → ℕ}

/-- Temporal prices for the two passes straddling a cluster. The bank is
inspected all the way through u + 31980H, before the impact. -/
structure Prefix (j : MachineStage g) (o : ℤ) (c z v u p : Time) : Prop where
  floor : 2*j.s.high ≤ v
  warm : v+267*j.s.high < u
  pay : u+40000*j.s.high = z
  span : z+1000*j.s.high ≤ v+reachSpan j.s
  begin : c+2*j.s.high+2*j.s.high ≤ p
  paid : p ≤ v
  window : ReturnWindow j o p (u+31980*j.s.high)

namespace Route
variable (route : Route j e c X z x b)
include route

theorem earlyFloor : 4*j.s.high < c :=
  route.cluster.old_enough route.init route.last

theorem noMark (lo : c ≤ t) (done : t ≤ e.v) (short : t ≤ c+1000000000*halfRead j.s)
    (dye : Bool) : ¬Splice.Mark j e.x t dye (12000*j.s.Q) := by
  intro mark
  obtain ⟨i,on,far,_,_⟩ := shortBridge j e.x X 0 (by have := stockWidth j;omega)
  have low := route.earlyFloor.le
  rw [show 4*j.s.high = 2*j.s.high+2*j.s.high by ring] at low
  obtain ⟨l,eq⟩ := exists_add_of_le (le_add_self.trans low)
  rw [add_comm] at eq
  have ready := le_of_add_le_add_right (low.trans eq.le)
  have quiet := route.cluster.columns eq.symm le_rfl i on far
  obtain ⟨m,base,_⟩ := mark i on
  have old : Stock j e.x (pitch j e.x i) t (12000*j.s.Q) := ⟨base,m⟩
  have limit : t ≤ c+(200:Time)*stride j.s := by
    unfold stride
    rw [show (200:Time)*(5000000*halfRead j.s) = 1000000000*halfRead j.s by ring]
    exact short
  have prior := Glass.Barrier.rewind quiet ready eq.symm 200 old (by unfold stepCost;omega)
    lo done (by simpa using limit)
  exact prior.old.former (route.last.stamp.1.2.2.2 i on).2

theorem beforeStrike (stop : z+1000*j.s.high ≤ e.v)
    (mark : Splice.Mark j e.x (z+1000*j.s.high) dye (12000*j.s.Q)) :
    ∃ v u p, Prefix j e.x c z v u p := by
  have before := route.anchor.trans (add_le_add_right (mul_le_mul_of_nonneg_right
    (by norm_num : (8:Time) ≤ 1000) zero_le) _)
  have long := lt_of_not_ge fun bound => route.noMark before stop bound dye mark
  have pos := Damage.positive j.s
  have size := Glass.Barrier.huge j
  let p := c+900000000*halfRead j.s
  obtain ⟨v,hv⟩ := exists_add_of_le (show 40400*j.s.high ≤ z by
    rify at long pos size ⊢;linarith only [long,pos,size,NNReal.coe_nonneg c])
  rw [add_comm] at hv
  let u := v+400*j.s.high
  have pv : p ≤ v := by
    unfold p
    rify at long hv pos size ⊢;linarith only [long,hv,pos,size]
  have pay : u+40000*j.s.high = z := by unfold u;rw [hv];ring
  have fee : u+31980*j.s.high+20*j.s.high ≤ z := by
    rw [←pay,add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have paid : u+31980*j.s.high ≤ e.v :=
    le_self_add.trans (fee.trans (le_self_add.trans stop))
  have start : c+2*j.s.high+2*j.s.high ≤ p := by
    unfold p
    rify at size pos ⊢;linarith only [size,pos]
  have low := route.earlyFloor.le
  rw [show 4*j.s.high = 2*j.s.high+2*j.s.high by ring] at low
  obtain ⟨l,eq⟩ := exists_add_of_le (le_add_self.trans low)
  rw [add_comm] at eq
  have span : attribSpan j.s = 846302829*halfRead j.s := by
    have cost : attribSpan j.s = (attribUnits:Time)*j.s.Q*j.s.high := by
      unfold attribSpan destruction tau attribUnits
      push_cast
      ring
    rw [cost,show attribUnits=846302829 by decide]
    unfold halfRead
    push_cast
    ring
  have broken : BrokenRow j e.x l p (u+31980*j.s.high) := by
    refine ⟨(route.cluster.pre paid fee).dry eq.symm le_rfl,?_,route.noMark le_self_add
      (pv.trans (le_self_add.trans (le_self_add.trans paid))) ?_⟩
    · unfold p
      rw [span]
      rify at size eq pos ⊢;linarith only [size,eq,pos]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  refine ⟨v,u,p,le_add_self.trans (start.trans pv),?_,pay,?_,start,pv,broken.window⟩
  · exact add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) pos) _
  refine le_trans ?_ (add_le_add_right (shortSpan j) _)
  rify at hv pos ⊢;linarith only [hv,pos]

end Route

end
end Gacs.Paper.Frontier.Cradle.Glass.Post
