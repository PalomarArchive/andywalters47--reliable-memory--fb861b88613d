module

public import Gacs.Paper.S14.Read

/-! Last local read under the actual computation
tests. The uptime assumption concerns the last upper
period only, not the entire earlier history. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Rob)

variable {S D : Type} {M : Rob S D} {h : History ℤ S}
    {x : ℤ} {t : Time}

def up (M : Rob S D) (h : History ℤ S) (x : ℤ) (t : Time) :=
  ∀ u, u ≤ t → t ≤ u+M.P.upper → M.L.present (h x u)

def observed (M : Rob S D) (h : History ℤ S) (x : ℤ) (t : Time) :=
  ∀ v, v ≤ t → t < v+M.P.upper → guard M h x v true

variable (p : passed M h) (r : rightConstant h) (f : finiteSwitches h)
    (a : up M h x t) (b : observed M h x t)

include p a b

/-- During an occupied upper period the last
switch is strictly less than one upper period old. -/
theorem last_switch (enough : M.P.upper ≤ t) :
    ∃ v, v ≤ t ∧ t < v+M.P.upper ∧ switch h x v := by
  obtain ⟨u,k⟩ := exists_add_of_le enough
  rw [add_comm] at k
  have pos := M.P.pos.trans_le M.P.ordered
  by_contra! z
  have ut : u ≤ t := le_self_add.trans_eq k.symm
  have g := b t le_rfl (lt_add_of_pos_right _ pos)
  have y : t < u+2*M.P.upper := by
    rw [k,two_mul,← add_assoc]
    exact lt_add_of_pos_right _ pos
  apply p x u .trans (by simp) (g _ ut y.le)
  apply Ten.long_central
  have l : u < u+2*M.P.upper := lt_add_of_pos_right _ (by positivity)
  have hi : t ≤ u+3*M.P.upper :=
    y.le.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  refine ⟨u,t,le_rfl,⟨l,le_self_add⟩,
    ⟨l.trans_le (add_le_add_left ut _),hi⟩,a _ ut k.le,k.ge,?_⟩
  rintro ⟨v,i,j,o⟩
  exact z v j (k.trans_lt (add_lt_add_left i _)) o

include r f

/-- The state seen at t was determined by a genuine
read less than two upper periods before t and at least
one quarter of a lower period earlier. -/
theorem last_read (enough : M.P.upper ≤ t) :
    ∃ u, u+M.P.lower/4 ≤ t ∧ t < u+2*M.P.upper ∧
      Ten.produced M.L M.Tr (Ten.neighborhood M.L M.B (atTime h u) x) (h x t) := by
  obtain ⟨y,l,k,o⟩ := last_switch p a b enough
  obtain ⟨v,d,m,z,latest'⟩ := latest r f x t
  have tv := k.trans_le (add_le_add_left (latest' y l o) _)
  have pos : 0 < v := by
    by_contra! e
    exact tv.not_ge ((add_le_add_left e _).trans (by simpa))
  obtain ⟨w,c,i,_⟩ := prior f pos m
  have occ : M.L.present (h x w) := by
    have vlo := (tsub_lt_iff_right enough).mpr tv
    obtain ⟨u,j,e⟩ := exists_between (max_lt i.1 vlo)
    have wu := (le_max_left _ _).trans_lt j
    have t' := tsub_le_iff_right.mp ((le_max_right _ _).trans j.le)
    have eq : h x w = h x u := by
      by_contra ne
      obtain ⟨w',ch,cu,sc⟩ := change_between r wu.le (Ne.symm ne)
      exact (cu.trans_lt e).not_ge (i.2.2 _ ch sc)
    rw [eq]; exact a _ (e.le.trans d) t'
  obtain ⟨u,_,e,y',_,pr⟩ := observation p r f c i occ (b v d tv)
  refine ⟨u,e.trans d,?_,z.symm ▸ pr⟩
  rw [two_mul,← add_assoc]
  exact tv.trans (add_lt_add_left y' _)

end
end Gacs.Paper.Fourteen
