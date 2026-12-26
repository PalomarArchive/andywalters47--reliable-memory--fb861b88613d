module

public import Gacs.Paper.Frontier.CradleClear
public import Gacs.Paper.Frontier.HueSource

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal Control
noncomputable section

namespace FirstHue
open Control Stage
set_option maxHeartbeats 820000
variable {p : Design} {δ : ℝ} {j : Stage p δ} {x y : ℤ} {t q : Time} {k : ℕ}

/-- At most 188 neighbouring generations are possible within 3001
dwells. Each step actually buys one additional body of guard. -/
theorem chase (r : Rise p δ) (big : 2*SelfOrg.cost ≤ p.plan.R)
    (init : (level r).startBirth) (quick : (level r).startQuick) (localInk : LocalInk r)
    (room : |x-r.x| + (k:ℤ)*Lift21.big p.plan r.n ≤ 198*Lift21.big p.plan r.n)
    (date : byStart r t) (clock : t < (k:Time)*(16*(level r).s.low))
    (birth : Ten.birth (level r).M.L (level r).h x t) :
    (level r).hue ((level r).h x t) = r.m.msg 0 := by
  induction k generalizing x t with
  | zero => simp at clock
  | succ k ih =>
    let j := level r
    have inside : inner r x := (le_add_of_nonneg_right (by unfold Lift21.big; positivity)).trans room
    by_cases early : t ≤ j.M.P.upper
    · exact localInk x inside t date birth (Or.inl early)
    rcases j.creation_source (lt_of_not_ge early) (clean r inside date) birth with ⟨b,arm⟩|alone
    · let y := Ten.shift x b j.M.B
      have dist : |y-x| ≤ Lift21.big p.plan r.n := by
        change _ ≤ (j.M.B:ℤ)
        cases b <;> simp [y,Ten.shift]
      have near : |y-r.x| + (k:ℤ)*Lift21.big p.plan r.n ≤ 198*Lift21.big p.plan r.n := by
        rw [Nat.cast_succ,add_mul,one_mul] at room
        have bound := abs_sub_le y x r.x
        omega
      have side : inner r y :=
        (le_add_of_nonneg_right (by unfold Lift21.big; positivity)).trans near
      obtain ⟨u,paid,born,ink⟩ := parent r big init quick side date rfl arm
      rw [Nat.cast_succ,add_mul,one_mul] at clock
      have smaller := lt_of_add_lt_add_right (paid.trans_lt clock)
      exact ink.symm.trans (ih near (le_self_add.trans (paid.trans date)) smaller born)
    -- The early guard propagates any earlier obstruction up to a date
    -- inside the isolation interval. This recovers the original LocalInk.
    have past := (Cradle.Splice.clearance r big init inside date birth).2 alone
    refine localInk x inside t date birth (Or.inr ?_)
    intro u _ before z seen
    have dist : 3*(j.M.B:ℤ) ≤ |z-x| :=
      le_of_not_gt fun near => past u before z near seen
    rw [le_abs] at dist
    apply Set.disjoint_left.mpr
    rintro i ⟨a₀,b₀⟩ ⟨t₀,t₁⟩
    change x-2*(j.M.B:ℤ) ≤ i at a₀
    change i < x+3*(j.M.B:ℤ) at b₀
    change i < z+(j.M.B:ℤ) at t₁
    omega

end FirstHue

end
end Gacs.Paper.Frontier
