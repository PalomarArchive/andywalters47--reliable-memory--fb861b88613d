module

public import Gacs.Paper.Time19.Timed
public import Gacs.Paper.Time19.Tasks

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.Pending WorkBand
open scoped Classical Control
noncomputable section

variable {g : Goal} {j : Stage (installed g) g.val} {o : ℤ}
  {lo hi t v w q r z : Time} {pivot : ℕ}

theorem afterward (low : t < v) (last : switch j.h o v) :
    ∃ z, Seven.nextSwitch j.h o t z ∧ z ≤ v := by
  have f : {w | t < w ∧ w ≤ v ∧ switch j.h o w}.Finite :=
    (j.ground.regular.finite o v).subset fun _ h => h.2
  have n : f.toFinset.Nonempty := ⟨v,f.mem_toFinset.mpr ⟨low,le_rfl,last⟩⟩
  have h : t < f.toFinset.min' n ∧ f.toFinset.min' n ≤ v ∧ switch j.h o (f.toFinset.min' n) :=
    f.mem_toFinset.mp (Finset.min'_mem _ _)
  refine ⟨_,⟨h.1,h.2.2,?_⟩,h.2.1⟩
  intro u tu stamp
  rcases le_total u v with l|l
  · exact Finset.min'_le _ _ (f.mem_toFinset.mpr ⟨tu,l,stamp⟩)
  exact h.2.1.trans l

end
end Gacs.Paper.Frontier.Time19
