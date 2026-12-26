module

public import Cont32.Quick
public import Race.Fine

/-! The first coin of a round on a ground, for the block form of growth. -/

@[expose] public section

namespace Moved.Gacs.Paper.Lift21.Many
open MeasureTheory Cont32 _root_.Gacs.Paper _root_.Gacs.Paper.SelfOrg _root_.Gacs.Paper.Eleven _root_.Gacs.Paper.Lift21
open Carried.Gacs.Paper.SelfOrg Carried.Gacs.Paper.Lift21
open scoped Classical ENNReal
noncomputable section
variable (G : Ground) {b : Bottom} {c : ℝ} (m : SelfOrg.Trial G b c) (u : Orbit b) (j : Bool) (x : ℤ) (a : Time)

theorem bottom_lane {ε : ℝ} (_h : ∀ k, bias b.plan.R m.η k ≤ ε) :
    Seven.tossed G m.matrix (atSite G b.plan 0 x a) ticket (ENNReal.ofReal (1/2+ε)) (compEvent G u m 0 (.rand j) x a) := by
  refine ((SelfOrg.first_coin G u m j x a).widen (fun z h => And.intro (SelfOrg.coin_place G x a h) h.1) Set.Subset.rfl).raise
    (G.exact (SelfOrg.Trial.near G m)) (ENNReal.ofReal_le_ofReal ?_) _
  have r : (23:ℝ) ≤ b.plan.R := by exact_mod_cast b.plan.large
  have f : 1/(b.plan.R:ℝ)^2 ≤ 1/16 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have z := (bias_tiny b.plan.large m.pos (below G m) 0).2.le.trans f
  simp only [bias,Finset.range_zero,Finset.sum_empty,add_zero] at z
  linarith

end
end Moved.Gacs.Paper.Lift21.Many
