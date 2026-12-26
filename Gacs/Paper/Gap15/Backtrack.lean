module

public import Gacs.Paper.Gap15.Noncrossing

/-! G → 15.16. Bound opposing healing by the nesting of actual donor calls, without postulating a bound on the number of movements. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {m : ℕ}

namespace Route
variable (v : Route m) {i j : ℕ}

/-- A site outside the furthest inward visit has a last
entry by an outward step, followed only by visits on its
outer side. The statement permits arbitrarily many returns. -/
theorem entered (k : i ≤ m) (e : 0 < v.debt i) :
    ∃ j < i, v.x (j+1) = v.x j-1 ∧ v.visit (j+1) i := by
  have l : v.x i < v.peak i := by
    have y := v.value i
    omega
  let H := (Finset.range (i+1)).filter fun j => v.x i < v.x j
  have p : H.Nonempty := by
    by_contra f
    exact l.not_ge (v.under _ fun j h =>
      le_of_not_gt fun g => f ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),g⟩⟩)
  let j := H.max' p
  have y := Finset.mem_filter.mp (Finset.max'_mem H p)
  have lim : j ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp y.1)
  have hd : v.x i < v.x j := y.2
  have ji : j < i := lt_of_le_of_ne lim (fun f => hd.ne (congrArg v.x f.symm))
  have under : ∀ r, j < r → r ≤ i → v.x r ≤ v.x i := by
    intro r a b
    exact le_of_not_gt fun h => a.not_ge (Finset.le_max' H r
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩))
  have d := under (j+1) (by omega) ji
  have j₁ := v.jump j (ji.trans_le k)
  exact ⟨j,ji,by omega,ji,by omega,under⟩

/-- A fresh animation raises the actual donor count. If
this count survives each nested excursion until the next
outward read from the same site, the retreating front cannot
return more than one healing span beyond its initial position. -/
theorem backstop (count : ℕ → ℕ)
    (full : ∀ i < m, v.x (i+1) = v.x i-1 → count i < healSpan)
    (nested : ∀ j i, j < i → i < m → v.x (j+1) = v.x j-1 →
      v.x (i+1) = v.x i-1 → v.visit (j+1) i → count j < count i) :
    v.x 0 ≤ v.x m + healSpan := by
  have y : ∀ i < m, v.x (i+1) = v.x i-1 → v.debt i ≤ count i := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro g k
      by_cases h : 0 < v.debt i
      · obtain ⟨j,l,a,w⟩ := v.entered g.le h
        rw [← v.balance w,v.push a]
        exact Nat.succ_le_of_lt ((ih j l (l.trans g) a).trans_lt (nested j i l g a k w))
      omega
  have z : v.debt m ≤ healSpan := by
    by_cases k : 0 < v.debt m
    · obtain ⟨j,a,b,h⟩ := v.entered le_rfl k
      rw [← v.balance h,v.push b]
      exact (y j a b).trans_lt (full j a b)
    omega
  have p := v.before (Nat.zero_le m)
  have t := v.value m
  omega

end Route

end
end Gacs.Paper.Gap15
