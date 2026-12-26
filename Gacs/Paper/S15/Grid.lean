module

public import Gacs.Paper.S15.Threshold

/-! One row of the trace in §15.1, first
on the actual marked path of Example 10.17.
At unit dwell no quarter-to-half loss or
interior observation date remains. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)

def tick (x : ℤ) (n : ℕ) : Event := ⟨x,n⟩

def intact (x : ℤ) (n : ℕ) := A.h x n ∉ A.M.L.bad

def soundRow (x : ℤ) (n : ℕ) :=
  ∀ y, |y-x| ≤ 1 → intact A y n

def inputRow (x : ℤ) (n : ℕ) :=
  Ten.neighborhood A.M.L A.M.B (atTime A.h n) x

def producedRow (x : ℤ) (n : ℕ) :=
  Ten.produced A.M.L A.M.Tr (inputRow A x n) (A.h x ↑(n+1))

structure Grid : Prop where
  width : A.M.B = 1
  period : A.M.P = Ten.one
  held : discrete A.h
  change : ∀ x n, intact A x n → switch A.h x n
  correct : ∀ x n, intact A x (n+1) → soundRow A x n → producedRow A x n

open Seven (MarkedRule Paths timeMark)
variable {q : ℕ} {ε : ℝ} {Tr : MarkedRule q} (m : timeMark Tr)
    (p : 0 ≤ ε) (u : 4*ε ≤ 1/2) (w : Paths (q+1))
    (F : Ten.Base q → Actor s) (C : Ten.Input (Actor s) → Bool → Kind → Prop)

def groundFloor : Scene s (Ten.Base q) (Strong.Word q × Bool) :=
  ⟨Ten.bottom m p u,Ten.mark Tr w,F,C⟩

/-- At one site on an integer date the
bottom clean predicate is precisely a cleared
flag. It imposes no condition on future rows. -/
theorem intact_date (x : ℤ) (n : ℕ) :
    intact (groundFloor m p u w F C) x n ↔ Ten.rows Tr w n x ∉ (Ten.base q).bad := by
  simp only [intact,groundFloor,Ten.bottom,Ten.mark,hold,Nat.floor_natCast]

/-- Every clean bottom point is a switch.
At a positive date the underlying letter has
changed by time marking, even when the row
before the update was bad. -/
theorem marked_switch (x : ℤ) (n : ℕ) (k : intact (groundFloor m p u w F C) x n) :
    switch (Ten.mark Tr w) x n := by
  cases n with
  | zero => exact Or.inl (by simp)
  | succ n =>
    have f := (intact_date m p u w F C x _).mp k
    have d := not_ne_iff.mp ((Ten.row_bad Tr w n x).not.mp f)
    rw [Nat.cast_succ]
    refine Or.inr ⟨_,predecessor (Ten.rows Tr w) _ n,?_⟩
    intro e
    have g := congrArg Prod.fst e
    rw [Ten.keep_time,hold,← Nat.cast_succ,Nat.floor_natCast,Ten.keep] at g
    exact m _ (d.symm.trans (congrArg Seven.Det g))

/-- With exactly the three unmarked old
letters, the physical neighborhood is the
true input, including both adjacency flags. -/
theorem marked_input (x : ℤ) (n : ℕ) (k : soundRow (groundFloor m p u w F C) x n) :
    inputRow (groundFloor m p u w F C) x n = Ten.intended w n x := by
  let ξ := atTime (Ten.mark Tr w) n
  have a (y : ℤ) (l : |y-x| ≤ 1) : (Ten.base q).present (ξ y) := k y l
  have b (y : ℤ) (l : |y-x| ≤ 1) : ξ y = (w n y,false) := by
    refine Prod.ext ?_ (Bool.eq_false_iff.mpr (a _ l))
    simp [ξ,atTime,Ten.keep_time,hold]
  have h : |x-x| ≤ 1 := by simp
  have d (j : Bool) : |Ten.shift x j 1-x| ≤ 1 := by cases j <;> simp [Ten.shift]
  have e (j : Bool) :
      Ten.port (Ten.base q) 1 ξ x j = ((w n (Ten.shift x j 1),false),true) := by
    rw [Ten.unit_port _ (a _ h) (a _ (d j)) trivial, b _ (d j)]
  change Ten.neighborhood (Ten.base q) 1 ξ x = _
  simp only [Ten.neighborhood,b _ h,e,Ten.intended]

/-- Example 10.17 provides all five grid
facts, for every raw history, alphabet projection
and caller predicate. This is independent of a
particular noise table or an almost-sure event. -/
theorem bottom_grid : Grid (groundFloor m p u w F C) := by
  refine ⟨rfl,rfl,held_discrete (Ten.rows Tr w),marked_switch m p u w F C,?_⟩
  intro x n k r
  have f := (intact_date m p u w F C x _).mp k
  have d := not_ne_iff.mp ((Ten.row_bad Tr w n x).not.mp f)
  rw [producedRow,marked_input m p u w F C x n r]
  refine ⟨⟨Bool.false_ne_true,fun _ => Bool.false_ne_true⟩,?_⟩
  change (Ten.base q).det (Ten.mark Tr w x ↑(n+1)) = Ten.baseTr Tr (Ten.intended w n x)
  rw [Ten.mark,hold,Nat.floor_natCast]
  exact Prod.ext (by rw [Ten.Alphabet.det]; change Seven.Det (Ten.rows Tr w (n+1) x).1 = _
                     rw [Ten.keep]; exact d) (Bool.eq_false_iff.mpr f)

end
end Gacs.Paper.Fifteen
