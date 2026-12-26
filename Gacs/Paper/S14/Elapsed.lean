module

public import Gacs.Paper.S14.AgeCalls

/-! A local elapsed-time bound. The initial dwell
may be partly used and the initial timer need not
be freshly loaded. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {a : Reading s S D}
    (k : Computing a) (i : ℤ) (c : S → Counter p₁)

def paid (t : Time) :=
  a.start + (meterAt a i c t:Time)*a.M.P.lower ≤
    t + ((meterAt a i c a.start:Time)+1)*a.M.P.lower

include k

/-- Between any two dates in a computation where
only March writes the age and its timer, each
increase of the meter costs one lower period except
possibly the very first. -/
theorem elapsed (l : i ∈ block a) (m : onlyMarch a i c) {t : Time}
    (r : t ∈ era a) : paid (a:=a) i c t := by
  let x := site a i
  let bad (y : Time) :=
    a.start < y ∧ y ≤ t ∧ switch a.h x y ∧ ¬paid (a:=a) i c y
  have base : ∀ v, a.start ≤ v → meterAt a i c v = meterAt a i c a.start →
      paid (a:=a) i c v := by
    intro v t' d
    unfold paid
    rw [d]
    exact add_le_add t' (mul_le_mul_of_nonneg_right le_self_add zero_le)
  have eq : ∀ {u v}, a.h x u = a.h x v → meterAt a i c u = meterAt a i c v := by
    intro u v h
    exact congrArg (fun z => ageMeter (a.F z).toCell (c z)) h
  by_contra b
  have f : (Set.ofPred bad).Finite :=
    (k.finiteChanges x t).subset fun _ z => ⟨z.2.1,z.2.2.1⟩
  have e : f.toFinset.Nonempty := by
    obtain ⟨v,d,s',h,n⟩ := latest k.right k.finiteChanges x t
    have z : a.start < v := by
      by_contra h'
      obtain ⟨y,q,g,m'⟩ := change_between k.right r.1
        (show a.h x t ≠ a.h x a.start from fun j => b (base t r.1 (eq j)))
      exact h' (q.trans_le (n _ g m'))
    refine ⟨v,f.mem_toFinset.mpr ⟨z,d,s',?_⟩⟩
    intro p
    apply b
    unfold paid at p ⊢
    rw [eq h]
    exact p.trans (add_le_add_left d _)
  let y := f.toFinset.min' e
  obtain ⟨h,y',sy,v'⟩ := f.mem_toFinset.mp (Finset.min'_mem _ e)
  change a.start < y at h
  obtain ⟨v,sv,g,_⟩ := prior k.finiteChanges (zero_le.trans_lt h) sy
  have ys := y'.trans r.2
  have step : (meterAt a i c y:Time) ≤ (meterAt a i c v:Time)+1 := by
    exact_mod_cast switch_meter a i c m _ _ h ys sv g
  have z := mul_le_mul_of_nonneg_right step (show 0 ≤ a.M.P.lower from zero_le)
  apply v'
  unfold paid
  by_cases j : v ≤ a.start
  · rw [← eq (throughout k.right g j h)] at z
    exact add_le_add h.le z
  have p : paid (a:=a) i c v := by
    by_contra ne
    exact g.1.not_ge (Finset.min'_le _ _ (f.mem_toFinset.mpr
      ⟨lt_of_not_ge j,g.1.le.trans y',sv,ne⟩))
  have q := lower k.test sv g
    (k.visible _ l _ ⟨(lt_of_not_ge j).le,g.1.le.trans ys⟩).1
    (own_guard _ (k.sound _ l _ ⟨h.le,ys⟩))
  unfold paid at p
  rw [add_mul,one_mul] at z
  refine (add_le_add_right z _).trans ?_
  rw [← add_assoc]
  refine (add_le_add_left p _).trans ?_
  rw [add_right_comm]
  exact add_le_add_left q _

end
end Gacs.Paper.Fourteen
