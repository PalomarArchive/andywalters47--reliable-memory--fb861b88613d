module

public import Gacs.Paper.Frontier.ReachAhead

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal Control
noncomputable section

namespace Reach
open Stage
variable {p : Design} {d : ℝ} {j : Stage p d} {x y z : ℤ} {b t : Time}

/-- LocalInput has paid even the leftmost guard time zero. The
target need not itself be inside the final interval yet. -/
theorem paid (r : Rise p d) (dist : |y-r.x| ≤ 79*Lift21.big p.plan r.n)
    (deadline : t ≤ start p.plan (r.n+1)) :
    SelfOrg.safe r.w (r.n+1) y 0 t (9*B p.plan.R (r.n+1)) := by
  intro z near u upper _ miss
  have small : 0 < (B p.plan.R (r.n+1):ℤ) := by
    exact_mod_cast (scales_pos p.plan.large (r.n+1)).1
  rw [abs_le] at dist near
  unfold Lift21.big at dist
  apply r.localInput.clean z _ _ u _ _ miss.1
  · change r.x-Lift21.guard*(B p.plan.R (r.n+1):ℤ) ≤ z
    norm_num [Lift21.guard,C₂,Twelve.span₀]
    omega
  · change z < r.x+(Lift21.guard+2:ℤ)*B p.plan.R (r.n+1)
    norm_num [Lift21.guard,C₂,Twelve.span₀]
    omega
  · simp only [Lift21.endDate,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    exact upper.trans (add_le_add_left deadline _)
  exact (show (Lift21.endDate p.plan r.n:Time) <
    Lift21.Ysize p.plan r.n*(Eleven.upper p.plan.R r.n:Time) by
      exact_mod_cast Time19.Chase.paidToZero p.plan r.n).trans_le le_add_self

/-- Preserve a short-lived contact until it can be spent at the
required date. The 25-dwell advance exceeds the 24-dwell lookback. -/
theorem prolong (persistence : replenish (shown p.orbit) j.w j.n)
    (safe : SelfOrg.safe j.w j.n y 0 (t+29*j.M.P.upper) (9*B p.plan.R j.n))
    (h : ∃ u ≤ t+29*j.M.P.upper, touches (shown p.orbit) j.w j.n y u) :
    ∃ v, t ≤ v ∧ v ≤ t+29*j.M.P.upper ∧ touches (shown p.orbit) j.w j.n y v := by
  obtain ⟨u,lim,hit⟩ := h
  have stays := SelfOrg.persistent j.w j.n p.orbit j.ok.1 persistence lim
    (x:=y) (fun z loc r le _ => safe z loc r le
      (lt_of_lt_of_le (show 0 < look p.plan j.n from by
        have := (scales_pos p.plan.large j.n).2.2
        unfold look; positivity) (le_trans le_add_self le_self_add)))
    (occupied_controls _ _ _ _ hit)
  obtain ⟨v,⟨vle,recent⟩,seen⟩ := stays.2
  refine ⟨v,?_,vle,seen⟩
  change t+29*j.M.P.upper < v+((26:Time)+2)*j.M.P.upper at recent
  rw [←NNReal.coe_lt_coe] at recent
  rw [←NNReal.coe_le_coe]
  push_cast at recent
  linarith [NNReal.coe_nonneg j.M.P.upper]

end Reach

end
end Gacs.Paper.Frontier
