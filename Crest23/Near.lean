module

public import Crest23.Dates
public import Crest23.Remote
public import Crest23.Twice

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



/-- The two possible orders at the strike each pay for a cold start
at the first grid point of a common spent strip. -/
theorem near_route (route : Spring.Route j e c X z x b)
    (near : b ≤ z+2000000*j.s.high)
    (soon : z < b+5000*halfRead j.s)
    (no : ∀ p, b ≤ p → RecentStamp j e.x p e.v → False)
    (long : b+9000000*halfRead j.s < e.v) : False := by
  rcases le_or_gt (16*z) (16*b+halfRead j.s) with close|cost
  · obtain ⟨q,n,chosen⟩ := route.pick close
    obtain ⟨i,on,mid,safe⟩ := remote route
    have cold := Onset.coldShort route chosen near close on mid safe long.le
    have strip : Onset.Strip j e b z q :=
      ⟨route.init,route.cluster.dry,chosen.after,chosen.stop⟩
    exact twice strip route no cold long (chosen.before.trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _))
  have bz : b ≤ z := by
    rify at cost ⊢;linarith only [cost,NNReal.coe_nonneg (halfRead j.s)]
  obtain ⟨q,n,chosen⟩ := Cross.pick route bz
  by_cases warm : Onset.fullHeat j e.x ⌈Onset.start j q⌉₊
  · obtain ⟨first,last,finish⟩ := Cross.hotShort route chosen soon long.le warm
    obtain ⟨p,after,stamp⟩ := Cross.from_hot route cost soon first last finish warm
    exact no p after stamp
  have strip : Onset.Strip j e b z q := by
    refine ⟨route.init,route.cluster.dry,?_,chosen.stop⟩
    simpa only [max_eq_right bz,max_self] using chosen.after
  have stock : q ≤ b+7000*halfRead j.s := by
    have cap := chosen.before
    rify at cap soon ⊢
    linarith only [cap,soon,NNReal.coe_nonneg (halfRead j.s)]
  exact twice strip route no warm long stock
end
end Gacs.Paper.Frontier.Cradle.Glass.Crest
