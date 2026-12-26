module

public import Gacs.Paper.Frontier.AttributionLink

/-! §20.6. Internal steps of a backward path have all their physical
guards inside the same §21.8 window. Pay for the issuer and the
read lag at each step. No extra damage test is assumed. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.Attribution
open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} (j : Stage p d)

/-- Close to a side of the window, the full seven-body guard can
cross its boundary. Leave those exits to the attribution proof. -/
def inside (x y : ℤ) :=
  2*|y-x| + 18*(j.M.B:ℤ) ≤ trickleReach p.base.plan j.n

/-- Either collapse a real physical read or its two-hop arm source in
one slice, or stop at an actual isolated birth. -/
def budget (a : ℕ) (r : Time) :=
  roomBefore p.base.plan j.n a r ∧ (j.n = 0 ∨ j.M.P.upper ≤ r)

def slice : Time := readSlice p.base.plan j.n

variable {j} {x y : ℤ} {v r : Time} {a : ℕ}

theorem window (clean : downward j.w j.n x a) (keep : inside j x y)
    (early : roomBefore p.base.plan j.n a r) :
    safe j.w j.n y r (due p.base.plan j.n a) (9*B p.base.plan.R j.n) := by
  intro z loc u hi lo
  have full : 2*|z-x| ≤ trickleReach p.base.plan j.n := by
    have h := abs_sub_le z y x
    change 2*|y-x| + 18*(B p.base.plan.R j.n:ℤ) ≤ _ at keep
    omega
  have speed : 23*(upper p.base.plan.R j.n:ℝ) ≤ upper p.base.plan.R (j.n+1) :=
    (Eleven.step p.base.plan.large j.n).bigH
  refine clean z full u ?_ ?_
  · rw [← NNReal.coe_le_coe] at hi ⊢
    push_cast at hi ⊢
    linarith
  unfold roomBefore at early
  unfold look at lo
  unfold due
  rw [← NNReal.coe_lt_coe] at lo ⊢
  rw [← NNReal.coe_le_coe] at early
  norm_num [Twelve.span₀] at lo early ⊢
  linarith [Nat.cast_nonneg (α := ℝ) (upper p.base.plan.R j.n)]

theorem price (j : Stage p d) : 1 ≤ 6 * slice j := by
  have pos := (scales_pos p.base.plan.large j.n).2.2
  have h : (1 : Time) ≤ upper p.base.plan.R j.n := by exact_mod_cast pos
  rw [slice,readSlice]
  rw [← NNReal.coe_le_coe] at h ⊢
  push_cast at *
  linarith

theorem earlier (clean : downward j.w j.n x a) (keep : inside j x y)
    (valid : budget j a r) (date : v ≤ due p.base.plan j.n a)
    (cost : r + slice j = v) (here : j.present y v) :
    (∃ z u, SelfOrg.recent p.base.plan j.n r u ∧ Segment j z u y v) ∨ isolated j y r v := by
  have k := window clean keep valid.1
  have span : r < v := by
    have s := price j
    rw [← NNReal.coe_le_coe] at s
    rw [← NNReal.coe_lt_coe,←cost]
    push_cast at *
    linarith
  apply step valid.2 span cost.ge _ here
  intro z loc t lo hi
  exact safe_guard (lo.trans_le le_self_add) le_rfl (hi.trans date) k (by omega)

end
end Gacs.Paper.Frontier.Stage.Attribution
