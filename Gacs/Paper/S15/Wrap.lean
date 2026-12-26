module

public import Gacs.Paper.S15.Use

/-! D15.7, using (8.5). Preserve the signed
age step across the Finish cut and horizontal
links, including the reverse orientation. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level}

/-- The cycle is long enough that ±1 are
their own minimal absolute representatives. -/
theorem long_age (s : Level) : 2 < s.U := by
  have h := stages s
  omega

/-- Crossing the cut from the last age
to zero contributes one. Reversing the
order contributes minus one. -/
theorem cut_offset {x y : Age s} (p : x.val = s.U-1) (q : y.val = 0) :
    offset x y = 1 ∧ offset y x = -1 := by
  have k := long_age s
  have h : (x.val:ZMod s.U) + 1 = 0 := by
    rw [← Nat.cast_succ,show x.val.succ = s.U by omega,ZMod.natCast_self]
  have l : (y.val:ZMod s.U)-(x.val:ZMod s.U) = 1 := by
    rw [q,Nat.cast_zero,sub_eq_iff_eq_add,add_comm,h]
  unfold Fourteen.offset
  rw [← neg_sub (y.val:ZMod s.U),l]
  exact ⟨Eight.amod_one k,Eight.amod_neg_one k⟩

/-- Same-period sibling ages have exactly
their ordinary signed difference. -/
theorem common_offset {x y : Cell s} (h : common x y) :
    offset x.age y.age = (y.age.val:ℤ)-x.age.val ∧
      |offset x.age y.age| ≤ 1 := by
  have k := long_age s
  simp only [common,layer] at h
  have e := direct_offset x.age y.age (by omega) (by omega)
  exact ⟨e,by rw [e,abs_le]; omega⟩

/-- Every current sibling step, including
one crossing the work-period cut, costs
at most one in absolute signed progress. -/
theorem sibling_offset {x y : Cell s} {j : Bool} (h : siblings x y j) :
    |offset x.age y.age| ≤ 1 := by
  rcases (link_facts _ _ _ h).1 with e|⟨_,a,b⟩|⟨_,a,b⟩
  · exact (common_offset e).2
  · rw [(cut_offset b a).2]; decide
  rw [(cut_offset b a).1]; decide

/-- A step toward the originating center
contributes zero or one. The ordinary-age
order can reverse at the cut. -/
theorem inward_age {x y : Cell s} {j : Bool} (h : siblings x y j) (d : ahead y x) :
    0 ≤ offset x.age y.age := by
  rcases (link_facts _ _ _ h).1 with e|⟨a,_⟩|⟨_,a,b⟩
  · rw [(common_offset e).1]
    rcases e with ⟨b,_⟩|⟨_,c,_⟩
    · exact False.elim (lt_asymm d b)
    omega
  · exact False.elim (lt_asymm d a)
  rw [(cut_offset b a).1]; decide

end
end Gacs.Paper.Fifteen
