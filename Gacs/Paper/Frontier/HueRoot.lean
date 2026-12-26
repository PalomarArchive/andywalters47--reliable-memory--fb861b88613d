module

public import Gacs.Paper.Frontier.HueGoal

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal Control
noncomputable section

namespace FirstHue
open Control Stage
set_option maxHeartbeats 820000

/-- Once physical color is identified, the original trace is a
genuine lower root. The chosen lower witness is outside the one hole. -/
theorem root : RootGoal := by
  intro p δ r scale hue z y hy v t d pos recent seen
  obtain ⟨u,q,out,hit,letter,color⟩ := OpeningCut.ink r scale z (OpeningCut.ready r)
  obtain ⟨matchColor,young⟩ := hue y hy v t d pos recent seen
  have beginAt : (SelfOrg.start p.plan r.n:Time) ≤ t := by
    have lr := recent.2
    rw [start_next,Nat.cast_add,Nat.cast_mul] at lr
    have span : ((Twelve.span₀:Time)+2)*Eleven.upper p.plan.R (r.n+1) ≤
        (C₂:Time)*Eleven.upper p.plan.R (r.n+1) :=
      mul_le_mul_of_nonneg_right (by norm_num [C₂,Twelve.span₀]) zero_le
    exact (le_of_add_le_add_right (lr.le.trans (add_le_add_right span _)))
  refine ⟨0,Lift21.Trace.localRoot beginAt out hit letter (color.trans matchColor.symm),?_⟩
  simp [young]

end FirstHue

end
end Gacs.Paper.Frontier
