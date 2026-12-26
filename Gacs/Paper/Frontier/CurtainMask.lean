module

public import Gacs.Paper.Frontier.CurtainGoal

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
theorem size (scale : Scale s.plan r) (room : Lift21.wideEnough ≤ s.plan.R) :
    2*radius + 60 ≤ 54*s.P := by
  have huge := (by decide : 210 * (1000000000:ℕ)^5 < Lift21.wideEnough).trans_le room
  rw [scale.rate] at huge
  have base : 1000000000 < s.plan.a := by
    by_contra! h
    exact huge.not_ge (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))
  have : s.plan.a ≤ s.P := (Eleven.divides_colony s.plan s.n).1
  unfold radius Twelve.reach delta
  omega

def bad (e : j.RecoveryWindow) (k : ℕ) :=
  k < j.s.Q ∧ ∃ t ∈ Set.Icc e.u e.v, ¬guard j.M j.h (Nineteen.place j.s e.y k) t true

theorem cover (e : j.RecoveryWindow) :
    ∃ z : ℕ, ∀ k, bad e k → z ≤ k ∧ k ≤ z+59 := by
  by_cases h : ∃ k, bad e k
  · obtain ⟨p,pq,u,du,hu⟩ := h
    refine ⟨p-30,?_⟩
    rintro k ⟨kq,w,dw,hw⟩
    have l : ¬k+30 ≤ p := fun far => hu (e.separated_tests kq pq far
      (dw.1.trans le_self_add) dw.2 (du.1.trans le_self_add) du.2 hw)
    have r : ¬p+30 ≤ k := fun far => hw (e.separated_tests pq kq far
      (du.1.trans le_self_add) du.2 (dw.1.trans le_self_add) dw.2 hu)
    omega
  exact ⟨0,fun k hk => (h ⟨k,hk⟩).elim⟩

theorem pair {W bit p z : ℕ} (hw : 0 < W) (fit : bit < W)
    (lo : z ≤ W*p+bit) (hi : W*p+bit < z+W) : z/W ≤ p ∧ p < z/W+2 := by
  have left : z/W < p+1 := by
    rw [Nat.div_lt_iff_lt_mul hw,Nat.add_mul,Nat.one_mul,Nat.mul_comm p]
    omega
  refine ⟨by omega,?_⟩
  by_contra! hn
  have a := Nat.mul_le_mul_left W hn
  have b := Nat.mod_add_div z W
  have c := Nat.mod_lt z hw
  rw [Nat.mul_add,Nat.mul_two] at a
  omega

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Curtain

