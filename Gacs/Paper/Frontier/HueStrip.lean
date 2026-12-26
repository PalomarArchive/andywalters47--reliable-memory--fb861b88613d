module

public import Gacs.Paper.Frontier.HueTint

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal Control
noncomputable section

namespace FirstHue
open Control Stage
set_option maxHeartbeats 820000
variable {p : Design} {δ : ℝ} {j : Stage p δ} {x y : ℤ} {t q : Time} {k : ℕ}

/-- Trace hue to the actual most recent occupation of this column.
There is no assumption on how many times it was vacated before then. -/
theorem episode (r : Rise p δ) (big : 2*SelfOrg.cost ≤ p.plan.R)
    (init : (level r).startBirth) (inside : inner r x) (date : byStart r t)
    (on : (level r).present x t) :
    let j := level r
    ∃ b, b ≤ t ∧ Ten.birth j.M.L j.h x b ∧ switch j.h x b ∧ IntervalChecks j.M j.h x b t ∧
      j.hue (j.h x t) = j.hue (j.h x b) := by
  let j := level r
  have off : ¬j.M.L.present (j.h x 0) := fun e =>
    (p.present j.n _).mp e (Reach.opens r.m r.w r.localInput.init r.n x)
  have reg : Regular j.M.L.vacancy j.M.B j.h := j.ground.regular
  obtain ⟨b,_,bt,born,sw,run⟩ := Seventeen.last_birth reg zero_le off on
  refine ⟨b,bt,born,sw,⟨j.ok.2,reg.right,reg.finite,run,fun _ _ vt =>
    clean r inside (vt.trans date)⟩,?_⟩
  let bad := {v | b ≤ v ∧ v ≤ t ∧ switch j.h x v ∧ j.hue (j.h x v) ≠ j.hue (j.h x b)}
  have fin : bad.Finite := (reg.finite x t).subset fun _ a => ⟨a.2.1,a.2.2.1⟩
  by_contra diff
  obtain ⟨v,vt,stamp,eq,last⟩ := Thirteen.latest reg.right reg.finite x t
  have ex : fin.toFinset.Nonempty := by
    refine ⟨v,fin.mem_toFinset.mpr ⟨last _ bt sw,vt,stamp,?_⟩⟩
    change j.hue (j.h x t) ≠ j.hue (j.h x b) at diff
    rw [eq] at diff
    exact diff
  let w := fin.toFinset.min' ex
  have entry : w ∈ bad := fin.mem_toFinset.mp (Finset.min'_mem _ _)
  obtain ⟨lo,hi,s,d⟩ := entry
  have low : b < w := lt_of_le_of_ne lo (by intro h; exact d (by rw [h]))
  obtain ⟨a,fromA,move,latest⟩ := Thirteen.prior reg.finite (zero_le.trans_lt low) s
  have ba := latest _ low sw
  have atime := move.1.le.trans hi
  have safe := clean r inside (hi.trans date)
  obtain ⟨u,_,lag,_,seen,act⟩ := Fourteen.observation j.ok.2 reg.right reg.finite
    fromA move (run _ ba atime) safe
  change j.h x u = j.h x a at seen
  have ut := le_self_add.trans lag
  have live : j.present x u := by
    change j.M.L.present (j.h x u)
    rw [seen]
    exact run _ ba atime
  have keep := noChange r big init inside (hi.trans date) live (run _ lo hi) ut
    (j.physical _ _ _ act)
  change j.hue (j.h x w) = j.hue (j.h x u) at keep
  rw [seen] at keep
  exact move.1.not_ge (Finset.min'_le _ _ (fin.mem_toFinset.mpr
    ⟨ba,atime,fromA,fun p => d (keep.trans p)⟩))

end FirstHue

end
end Gacs.Paper.Frontier
