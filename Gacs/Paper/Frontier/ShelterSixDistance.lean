module

public import Gacs.Paper.Frontier.ShelterSixBudget

/-! Even padding the front by the entire restoration allowance and
the rear by the call test leaves the actual risk sets separated. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
namespace Six
variable {D : Design} {δ : ℝ} {j : Stage D δ} {e : j.RecoveryWindow}
    {r k : Fin 3} {i : ℕ} {t v a b : Time}

variable {c d : Time}
theorem far {m n : ℕ} (z : Ascent e i t) (x : Gate e i t m b) (y : Gate e i t n c)
    (le : m + 124000002 < n) {u v : Time} (p : u ∈ padded j.s a b)
    (q : v ∈ padded j.s c d) : ¬Twenty.narrow j.s u v := by
  have spread := Gate.distant z x y le
  have l := p.1
  have h := q.2
  intro bad
  have near := (abs_lt.mp bad).1
  rw [← NNReal.coe_lt_coe] at spread
  rw [← NNReal.coe_le_coe] at l h
  push_cast at spread l h
  linarith only [near,spread,l,h,NNReal.coe_nonneg j.s.high]

theorem spaced {F : Fin 3 → Set Time}
    (dir : ∀ r k, r < k → ∀ u ∈ F r, ∀ v ∈ F k, ¬Twenty.narrow j.s u v) :
    Twenty.separated j.s F := by
  intro r k ne u p v q
  rcases lt_or_gt_of_ne ne with a|a
  · exact dir _ _ a u p v q
  unfold Twenty.narrow
  rw [abs_sub_comm]
  exact dir _ _ a v q u p

#print axioms far

end Six
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
