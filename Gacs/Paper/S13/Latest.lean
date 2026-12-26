module

public import Gacs.Paper.S13.Protect

/-! Getting a fresh observation from the actual dwell
and atomicity tests. The first step uses only the
regularity of §4 histories. -/

@[expose] public section

namespace Gacs.Paper.Thirteen

open MeasureTheory Twelve
open scoped Classical ENNReal
noncomputable section

variable {S : Type} {h : History ℤ S} {x : ℤ} {u v : Time}

/-- Two unequal values have a switch in between,
using right constancy and a left interval of agreement
extending from the earlier date to the first change. -/
theorem change_between (r : rightConstant h) (l : u ≤ v) (d : h x v ≠ h x u) :
    ∃ a, u < a ∧ a ≤ v ∧ switch h x a := by
  let A := {a | u ≤ a ∧ h x a ≠ h x u}
  have ne : A.Nonempty := ⟨v,l,d⟩
  have low : BddBelow A := ⟨u,fun _ e => e.1⟩
  obtain ⟨w,p,z⟩ := r x u
  have a : u < sInf A := p.trans_le
    (le_csInf ne (fun _ e => le_of_not_gt (fun k => e.2 (z _ e.1 k))))
  refine ⟨sInf A,a,csInf_le low ⟨l,d⟩,Or.inr ⟨h x u,⟨u,a,?_⟩,?_⟩⟩
  · intro t i j
    exact by_contradiction fun f => j.not_ge (csInf_le low ⟨i.le,f⟩)
  · intro g
    obtain ⟨w',p',z'⟩ := r x (sInf A)
    obtain ⟨t,k,m⟩ := exists_lt_of_csInf_lt ne p'
    exact k.2 ((z' t (csInf_le low k) m).trans g)

/-- The latest switching time at or before v exists,
and its state is still the observed state at v. -/
theorem latest (r : rightConstant h) (f : finiteSwitches h) (x : ℤ) (v : Time) :
    ∃ u, u ≤ v ∧ switch h x u ∧ h x v = h x u ∧
      ∀ t, t ≤ v → switch h x t → t ≤ u := by
  have a := f x v
  have b : a.toFinset.Nonempty :=
    ⟨0,a.mem_toFinset.mpr ⟨zero_le,Or.inl rfl⟩⟩
  let u := a.toFinset.max' b
  have e : u ≤ v ∧ switch h x u := a.mem_toFinset.mp (Finset.max'_mem _ _)
  have m : ∀ t, t ≤ v → switch h x t → t ≤ u :=
    fun t l d => Finset.le_max' _ _ (a.mem_toFinset.mpr ⟨l,d⟩)
  refine ⟨u,e.1,e.2,?_,m⟩
  by_contra g
  obtain ⟨t,i,j,k⟩ := change_between r e.1 g
  exact i.not_ge (m t j k)

/-- There is an immediately preceding switch at
every positive switch. The predecessor may be zero. -/
theorem prior (f : finiteSwitches h) (p : 0 < v) (s : switch h x v) :
    ∃ u, switch h x u ∧ Seven.nextSwitch h x u v ∧
      ∀ t, t < v → switch h x t → t ≤ u := by
  have a : {t | t < v ∧ switch h x t}.Finite :=
    (f x v).subset fun _ e => ⟨e.1.le,e.2⟩
  have b : a.toFinset.Nonempty := ⟨0,a.mem_toFinset.mpr ⟨p,Or.inl rfl⟩⟩
  let u := a.toFinset.max' b
  have e : u < v ∧ switch h x u := a.mem_toFinset.mp (Finset.max'_mem _ _)
  have m : ∀ t, t < v → switch h x t → t ≤ u :=
    fun t l d => Finset.le_max' _ _ (a.mem_toFinset.mpr ⟨l,d⟩)
  exact ⟨u,e.2,⟨e.1,s,fun t i j => le_of_not_gt fun k => i.not_ge (m t k j)⟩,m⟩

end
end Gacs.Paper.Thirteen
