module

public import Gacs.Paper.Frontier.TraverseTravel

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal Control
noncomputable section

namespace Traverse
open Control Stage
set_option maxHeartbeats 820000
variable {p : Design} {δ : ℝ} {j : Stage p δ} {x y z : ℤ} {a t b u : Time} {i : Bool} {n : ℕ}
local notation "H" => j.M.P.upper
local notation "L" => j.M.P.lower
local notation "B₀" => j.M.B
local notation "W₀" => (B p.plan.R (j.n+1):ℤ)
local notation "D₀" => (SelfOrg.due p.plan j.n n : Time)

/-- Every paid stop has a late contact and a simultaneous neighbour
on demand. The contact date may depend on which neighbour we want. -/
theorem stop (clean : downward j.w j.n x n)
    (fill : replenish (shown p.orbit) j.w j.n)
    (fronts : Front j) (near : |y-x| ≤ W₀) (start : (n:Time) ≤ b) (late : H < b)
    (time : b+budget j ≤ D₀) (on : control (shown p.orbit) j.w j.n y b) :
    ∃ z, |z-y| < (B₀:ℤ) ∧ ∀ i, encounter j z i b (b+budget j) := by
  have early : roomBefore p.plan j.n n b := start.trans le_self_add
  have before : b+1000000050*H ≤ b+budget j :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  obtain ⟨r,⟨lim,last⟩,z,d,loc,hit⟩ := (hold clean fill near early
    le_self_add (before.trans time) on).2
  change |z-y| < (B₀:ℤ) at loc
  have low : b+cost j ≤ r := by
    change b+1000000050*H < r+((26:Time)+2)*H at last
    unfold cost
    rw [←NNReal.coe_lt_coe] at last
    rw [←NNReal.coe_le_coe]
    push_cast at last ⊢
    linarith [NNReal.coe_nonneg H]
  have high : r+22*H ≤ b+budget j := by
    refine (add_le_add_left lim _).trans ?_
    unfold budget
    rw [←NNReal.coe_le_coe]
    push_cast
    linarith [NNReal.coe_nonneg H]
  have safe := Stage.Attribution.window clean (band (j:=j) (x:=x) (y:=z)
    (by have := abs_sub_le z y x; omega)) early
  have g : paid j z b (r+22*H) := by
    have lt : 0 < look p.plan j.n := by
      have := (scales_pos p.plan.large j.n).2.2
      unfold look
      positivity
    intro w dist v day
    exact safe_guard (lt_add_of_pos_right b lt) day.1 (day.2.trans (high.trans time)) safe (by omega)
  refine ⟨z,loc,fun i => ?_⟩
  obtain ⟨v,day,h⟩ := fronts z i b r late low g (j.display.mp hit).1
  exact ⟨v,⟨day.1,day.2.trans high⟩,h⟩

theorem stepPitch {w : ℤ}
    (here : |z-y| < (B₀:ℤ)) (step : |w-y| ≤ (B₀:ℤ))
    (meet : ∀ i, encounter j z i a t) :
    ∃ r ∈ Set.Icc a t, touches (shown p.orbit) j.w j.n w r := by
  by_cases good : |z-w| < (B₀:ℤ)
  · obtain ⟨v,h,l,_⟩ := meet true
    exact ⟨v,h,z,_,good,j.display.mpr ⟨l,rfl⟩⟩
  let dir : Bool := decide (z ≤ w)
  have aim : if dir then z+B₀ ≤ w ∧ w < z+2*(B₀:ℤ)
      else w+B₀ ≤ z ∧ z < w+2*(B₀:ℤ) := by
    simp only [dir,decide_eq_true_eq]
    rw [abs_le] at step
    rw [abs_lt] at good here
    split <;> omega
  obtain ⟨r,day,on,q,face,up⟩ := meet dir
  exact ⟨r,day,not_not.mp fun none => Reach.emptyFront aim on none face up⟩

end Traverse

end
end Gacs.Paper.Frontier
