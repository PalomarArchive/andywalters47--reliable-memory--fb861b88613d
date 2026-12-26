module

public import Cont.Turned11
public import Cont.Captured

/-! **The new row is fresh** (`fresh`, `Mine.Captured`) at each date up to 2 * 10^12 upper dwells after its last conversion:
`Clean.new_row` in the words of the capture. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z : ℤ} {a N n q : ℕ} {D : Bool}

/-- **The new row is fresh.** Position i₀ holds the arm cell at date q, all positions are claims at date q+1. -/
theorem Clean.fresh_row (C : Clean j z a N) (R : Row j z a N D) (Cd : Cold j z a N D) (Qt : Hush j z a N D)
    (Lw : Low j z a N D) {s i₀ : ℕ} (sH : 7*highN j.s ≤ s)
    (fill : ∀ i, i < j.s.Q → ∀ m, m ≤ s+15*highN j.s → tArm j z a N D i m)
    (link : ∀ i, i+1 < j.s.Q → ∀ m, s ≤ m → m ≤ s+15*highN j.s →
      tAge j z a D (i+1) m ≤ tAge j z a D i m ∧ tAge j z a D i m ≤ tAge j z a D (i+1) m+1)
    (wide : 160000000000000000 ≤ j.s.Q) (sq : s ≤ q) (x : tArm j z a N D i₀ q)
    (all : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → claim j z k (date a (q+1)))
    (qn : q+1 ≤ n) (near : n ≤ q+1+2000000000000*highN j.s) (nN : n ≤ N) : fresh j z a n := by
  obtain ⟨w,y,l⟩ := C.new_row R Cd Qt Lw sH fill link wide sq x all qn near nN
  refine ⟨w,fun k k0 kQ => ?_,?_⟩
  · have h := y k k0 kQ
    unfold cellAt at h
    simp only [spot,ite_true] at h
    rw [show ((k.toNat:ℕ):ℤ) = k by omega] at h
    exact h
  · unfold cellAt at l
    simp only [spot,ite_true] at l
    exact l

end
end Gacs.Paper.SteadyBirth
