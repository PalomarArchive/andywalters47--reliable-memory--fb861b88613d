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

/-- Start at the old dry band when the hit is close. Otherwise
use two full dwells ending nineteen dwells before the hit. Both
choices precede every possible smudge that could spoil that seed. -/
theorem seed (z : Ascent e i t) (ua : e.u ≤ a) (ab : a+2*j.s.high ≤ b)
    (dry : ¬risk e a b) (date : v ∈ Set.Icc a t)
    (badAt : ¬members j.r j.h e.y v) :
    ∃ c d, a ≤ c ∧ c+2*j.s.high ≤ d ∧ d ≤ v ∧ v ≤ d + 62000000*j.s.high ∧
      ∀ y ∈ Set.Icc c d, members j.r j.h e.y y := by
  have uv := ua.trans date.1
  obtain ⟨w,hit,up,lo⟩ := (z.measured v ⟨uv,date.2⟩).2.2 badAt
  have before : b+3*j.s.high < w := lt_of_not_ge fun h =>
    dry ⟨w,hit.2,h,date.1.trans lo⟩
  have bv : b < v := lt_of_add_lt_add_right (before.trans_le up)
  by_cases near : w ≤ b+19*j.s.high
  · refine ⟨a,b,le_rfl,ab,bv.le,?_,?_⟩
    · simp only [← NNReal.coe_le_coe,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat] at near lo ⊢
      linarith only [near,lo,NNReal.coe_nonneg j.s.high]
    intro y dy
    by_contra bad
    obtain ⟨u,h,h₁,h₂⟩ := (z.measured y
      ⟨ua.trans dy.1,dy.2.trans (bv.trans_le date.2).le⟩).2.2 bad
    exact dry ⟨u,h.2,h₁.trans (add_le_add_left dy.2 _),dy.1.trans h₂⟩
  have first : a+21*j.s.high ≤ w := by
    replace near := (lt_of_not_ge near).le
    simp only [← NNReal.coe_le_coe,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat] at near ab ⊢
    linarith only [near,ab]
  obtain ⟨c,hc⟩ := exists_add_of_le (show 21*j.s.high ≤ w from le_add_self.trans first)
  have ac : a ≤ c := by rw [hc,add_comm] at first; exact le_of_add_le_add_left first
  have small : c+2*j.s.high ≤ v := by
    rw [hc] at up
    simp only [← NNReal.coe_le_coe,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat] at up ⊢
    linarith only [up,NNReal.coe_nonneg j.s.high]
  refine ⟨c,c+2*j.s.high,ac,le_rfl,small,?_,?_⟩
  · rw [hc] at lo
    simp only [← NNReal.coe_le_coe,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat] at lo ⊢
    linarith only [lo,NNReal.coe_nonneg j.s.high]
  intro y dy
  by_contra bad
  obtain ⟨u,h,h₁,_⟩ := (z.measured y
    ⟨(ua.trans ac).trans dy.1,(dy.2.trans small).trans date.2⟩).2.2 bad
  have close := (abs_lt.mp (Twenty.brief j.r j.h e.guarded hit.2 h.2)).2
  rw [hc] at close
  have lim := dy.2
  rw [← NNReal.coe_le_coe] at h₁ lim
  push_cast at close h₁ lim
  linarith only [close,h₁,lim,NNReal.coe_nonneg j.s.high]

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Curtain

