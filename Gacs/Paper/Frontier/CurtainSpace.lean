module

public import Gacs.Paper.Frontier.CurtainMask

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Curtain
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Parity Live.Parity.Height
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
variable {D : Design} {δ : ℝ} {j : Stage D δ} {e : j.RecoveryWindow}
    {k i l r : ℕ} {s : Level} {t v a b u w : Time}

/-- One mask chosen for the full window, before looking at any
evaluation, bank or voltage. Each unmasked bit has a protected cone. -/
theorem spaceWithEdge (e : j.RecoveryWindow)
    (scale : Scale j.s.plan r) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (h : j.s.plan.h = 129) (huge : 100000000000 ≤ j.s.Q) :
    ∃ scar : Fin 2 → ℕ, scar 0 = 0 ∧ ∀ p, Twenty.outside scar p → p < checks j.s + 8 →
      ∀ bit, bit < 54*j.s.P →
        inside j.s (54*j.s.P*p+bit) radius ∧
        j.cleanStrip e.y (54*j.s.P*p+bit) radius e.u e.v := by
  obtain ⟨z,all⟩ := cover e
  let W := 54*j.s.P
  have sz : 2*radius + 60 ≤ W := size scale room
  have pos : 0 < W := by omega
  have usd : 11*((checks j.s + 8)*W) ≤ 2*j.s.Q :=
    Recover.packed j.s scale h
  let scar : Fin 2 → ℕ := fun n => if n = 0 then 0 else (z-radius)/W
  refine ⟨scar,rfl,?_⟩
  intro p away hp bit hbit
  change bit < W at hbit
  have far : 2 ≤ p := by
    have left : ¬(0 ≤ p ∧ p < 0+2) := away 0
    omega
  have low := Nat.mul_le_mul_left W far
  have high := Nat.mul_le_mul_right W (show p+1 ≤ checks j.s+8 from hp)
  rw [Nat.mul_two] at low
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm p] at high
  have mid : inside j.s (W*p+bit) radius := by
    have : radius = 1000000063 := rfl
    unfold Stage.inside
    omega
  refine ⟨mid,?_⟩
  intro k near w date
  by_contra badAt
  obtain ⟨start,stop⟩ := all k ⟨(around.inner mid near).2.trans' (Nat.lt_succ_self k),w,date,badAt⟩
  apply away 1
  change (z-radius)/W ≤ p ∧ p < (z-radius)/W+2
  have x : around (W*p+bit) radius k := near
  unfold Stage.around at x
  exact pair pos hbit (by omega) (by omega)

theorem space (e : j.RecoveryWindow)
    (scale : Scale j.s.plan r) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (h : j.s.plan.h = 129) (huge : 100000000000 ≤ j.s.Q) :
    ∃ scar : Fin 2 → ℕ, ∀ p, Twenty.outside scar p → p < checks j.s + 8 →
      ∀ bit, bit < 54*j.s.P →
        inside j.s (54*j.s.P*p+bit) radius ∧
        j.cleanStrip e.y (54*j.s.P*p+bit) radius e.u e.v := by
  obtain ⟨scar,_,safe⟩ := spaceWithEdge e scale room h huge
  exact ⟨scar,safe⟩

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Curtain


