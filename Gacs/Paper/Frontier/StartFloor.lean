module

public import Gacs.Paper.Frontier.Prelude

/-! §21.3 → §§16.4, 19.5. The first physical dwell has no vacant left limit, even on paths whose first transition is faulty. The guarded birth input is therefore needed only on simulated floors. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

namespace Stage
variable {p : Design} {d : ℝ} {j : Stage p d}



theorem noFirstPhysicalBirth (level : j.n = 0) (x : ℤ) (t : Time) (h : t ≤ j.M.P.upper) :
    ¬ Ten.birth j.M.L j.h x t := by
  rcases j with ⟨trial,n,w,start,test⟩
  change n = 0 at level
  subst n
  change t ≤ ((Eleven.upper p.plan.R 0 : ℕ) : Time) at h
  rw [Eleven.upper,Nat.cast_one] at h
  rintro ⟨_,y,⟨u,lt,still⟩,vac⟩
  obtain ⟨v,after,before⟩ := exists_between lt
  have old := still v after before
  change Ten.rows p.base.tr w ⌊v⌋₊ x = y at old
  rw [Nat.floor_eq_zero.mpr (before.trans_le h)] at old
  subst y
  exact vac (by change ¬ false = true;decide)

theorem startFloor (level : j.n = 0) : j.startBirth :=
  fun x t h _ birth => (noFirstPhysicalBirth level x t h birth).elim

theorem start_from_higher (upper : 0 < j.n → j.startBirth) : j.startBirth :=
  (Nat.eq_zero_or_pos j.n).elim startFloor upper

end Stage

end
end Gacs.Paper.Frontier
