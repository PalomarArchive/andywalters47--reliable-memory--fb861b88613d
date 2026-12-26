module

public import Gacs.Paper.Frontier.DuetImpactWideGoal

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

set_option exponentiation.threshold 6000 in
/-- At every installed floor a single symbol is wider than both
shoulders of the reserve cone and the full guard diameter. -/
theorem wideFee (scale : Scale s.plan r) (room : Lift21.wideEnough ≤ s.plan.R) :
    2*1000000000000000 + 60 ≤ 54*s.P := by
  have huge := (by decide : 210 * (1000000000000000:ℕ)^5 < Lift21.wideEnough).trans_le room
  rw [scale.rate] at huge
  have base : 1000000000000000 < s.plan.a := by
    by_contra! h
    exact huge.not_ge (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))
  have : s.plan.a ≤ s.P := (Eleven.divides_colony s.plan s.n).1
  omega

/-- One mask chosen for the full window, before looking at any
evaluation, bank or voltage. Each unmasked bit has a protected cone. -/
theorem largeShoulders (e : j.RecoveryWindow)
    (scale : Scale j.s.plan r) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (h : j.s.plan.h = 129) (_huge : 100000000000 ≤ j.s.Q) :
    ∃ scar : Fin 2 → ℕ, scar 0 = 0 ∧ ∀ p, Twenty.outside scar p → p < checks j.s + 8 →
      ∀ bit, bit < 54*j.s.P →
        inside j.s (54*j.s.P*p+bit) 1000000000000000 ∧
        j.cleanStrip e.y (54*j.s.P*p+bit) 1000000000000000 e.u e.v := by
  obtain ⟨z,all⟩ := cover e
  let W := 54*j.s.P
  have sz : 2*1000000000000000 + 60 ≤ W := wideFee scale room
  have pos : 0 < W := by omega
  have usd : 11*((checks j.s + 8)*W) ≤ 2*j.s.Q :=
    Recover.packed j.s scale h
  let scar : Fin 2 → ℕ := fun n => if n = 0 then 0 else (z-1000000000000000)/W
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
  have mid : inside j.s (W*p+bit) 1000000000000000 := by
    unfold Stage.inside
    omega
  refine ⟨mid,?_⟩
  intro k near w date
  by_contra badAt
  obtain ⟨start,stop⟩ := all k ⟨(around.inner mid near).2.trans' (Nat.lt_succ_self k),w,date,badAt⟩
  apply away 1
  change (z-1000000000000000)/W ≤ p ∧ p < (z-1000000000000000)/W+2
  have x : around (W*p+bit) 1000000000000000 k := near
  unfold Stage.around at x
  exact pair pos hbit (by omega) (by omega)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Curtain



