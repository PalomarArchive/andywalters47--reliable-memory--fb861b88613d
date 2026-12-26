module

public import Gacs.Paper.S15.Outer

/-! Tests of pp.149–150 and p.155
against D12.4 and §14.4. These are
distance and current-column tests only.
Reachability as a full trace is separate. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable (s : Level)

/-- From the p.134 birth position either
proposed germ end lies strictly farther
than 2.1Q. The ranges alone thus cannot
supply the second estimate of 15.8(a). -/
theorem germ_extent (j : Bool) :
    21*(s.Q:ℤ) < 10*|germEnd s j - center s| := by
  have q := (stages s).1
  cases j <;> simp only [germEnd,center,Bool.false_eq_true,ite_false,ite_true]
  · rw [abs_of_nonpos (by omega)]; omega
  rw [abs_of_nonneg (by omega)]; omega

def lateGerm (m : Bool) : Cell s :=
  {jointCell s false with
    kind := .germ
    addr := ⟨-(s.Q:ℤ) - (if m then 1 else 2),by
      have := (stages s).1
      rw [Set.mem_Ico]; split <;> omega⟩
    age := ⟨s.stop+2*s.Q,by
      have := (stages s).1
      unfold Level.U; omega⟩}

def lateView : Ten.Input (Cell s) :=
  ⟨lateGerm s false,fun j => lateGerm s j,fun j => j⟩

/-- Both sites satisfy the record checks.
The right neighbor is a same-period sibling
and the missing left port leaves an exposed
germ at raw address −Q−2. -/
theorem late_exposed :
    (∀ j, valid (lateGerm s j)) ∧
    siblings (lateGerm s false) (lateGerm s true) true ∧
    common (lateGerm s false) (lateGerm s true) ∧
    exposed (lateView s) false ∧ (lateView s).center.addr.val < -(s.Q:ℤ) := by
  have q := (stages s).1
  have d : common (lateGerm s false) (lateGerm s true) := by
    apply Or.inr
    refine ⟨?_,le_rfl,Nat.le_succ _⟩
    simp only [lateGerm,ahead,centerDist,center,Bool.false_eq_true,ite_false,ite_true]
    rw [abs_of_nonpos (by omega),abs_of_nonpos (by omega)]
    omega
  refine ⟨fun j => ⟨trivial,fun t => False.elim (Bool.false_ne_true t)⟩,?_,d,?_,?_⟩
  · refine ⟨by simp [lateGerm,Kind.live],by simp [lateGerm,Kind.live],
      Or.inl ⟨d,?_,Iff.rfl,?_,?_⟩,rfl,fun _ _ _ _ => ⟨rfl,rfl⟩⟩
    all_goals simp [growthLink,lateGerm,sign]
    omega
  · simp [exposed,lateView,lateGerm,paired,legitimate,Kind.live,Kind.extension,
      germEnd,outward,center]
    omega
  simp [lateView,lateGerm]

/-- This address exception remains away
from all three numerical age values in
14.17, even measuring across the age cut. -/
theorem late_age :
    let a := (lateGerm s false).age.val
    ∀ i ∈ ({0,s.compute,s.stop} : Set ℕ), i+delta < a ∧ a+delta < i+s.U := by
  have z := stages s
  simp only [lateGerm,Set.mem_insert_iff,Set.mem_singleton_iff,delta,Level.U]
  intro i m
  omega

end
end Gacs.Paper.Fifteen
