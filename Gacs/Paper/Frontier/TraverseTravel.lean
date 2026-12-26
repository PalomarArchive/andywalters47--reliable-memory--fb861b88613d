module

public import Gacs.Paper.Frontier.TraverseFront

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

/-- The recent upper sighting comes with a genuine observation of
the leftmost base. Only that one occurrence will be transported. -/
theorem anchor (top : controlledUp p.orbit j.w j.n x n) :
    ∃ z q, |z-x| ≤ W₀ ∧ q ≤ (n:Time) ∧ roomBefore p.plan j.n n q ∧ j.present z q := by
  obtain ⟨r,date,z,d,near,seen⟩ := (top x (by
    unfold downArea trickleReach
    simp only [sub_self,abs_zero,mul_zero]
    positivity)).2
  have up := (Twenty.shown_letter p.qread j.w (j.n+1) seen).1
  obtain ⟨q,last,_,_⟩ := actual (p.qread.read j.n) _ (grid p.qread j.w j.n) up
  refine ⟨z,q,near.le,last.1.trans date.1,?_,(Twenty.endpoints p.qread j.w j.n q
    (Twenty.Attribution.span_end p.qread j.w j.n last.2.2.1.2.2)).1⟩
  have h : r ≤ q+upper p.base.plan.R (j.n+1) :=
    last.2.1.le.trans (add_le_add_right (look_fits j.s) q)
  change roomBefore p.base.plan j.n n q
  unfold roomBefore
  have f := date.2
  rw [← NNReal.coe_lt_coe] at f
  rw [← NNReal.coe_le_coe] at h ⊢
  norm_num [p₀] at f h ⊢
  linarith

theorem band (near : |y-x| ≤ W₀+(B₀:ℤ)) : Stage.Attribution.inside j x y := by
  change |y-x| ≤ W₀+(B p.plan.R j.n:ℤ) at near
  change 2*|y-x|+18*(B p.plan.R j.n:ℤ) ≤ trickleReach p.plan j.n
  unfold trickleReach
  have big : 23*B p.plan.R j.n ≤ B p.plan.R (j.n+1) :=
    (Eleven.step p.plan.large j.n).bigW
  omega

/-- Persistence at a single base, within the common downward guard. -/
theorem hold (clean : downward j.w j.n x n)
    (fill : replenish (shown p.orbit) j.w j.n)
    (near : |y-x| ≤ W₀) (early : roomBefore p.plan j.n n a)
    (l : a ≤ b) (hi : b ≤ D₀) (on : control (shown p.orbit) j.w j.n y a) :
    control (shown p.orbit) j.w j.n y b := by
  have safe := Stage.Attribution.window clean (band (j:=j)
    (near.trans (le_add_of_nonneg_right (Int.natCast_nonneg _)))) early
  exact SelfOrg.persistent j.w j.n p.orbit j.ok.1 fill l
    (fun z loc r h => safe z loc r (h.trans (add_le_add_left hi _))) on

end Traverse

end
end Gacs.Paper.Frontier
