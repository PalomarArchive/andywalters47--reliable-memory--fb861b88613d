module

public import Gacs.Paper.Gap15.ClockWarmStep

/-! G · §16.4 → §20.2. A single charge of 2820 + 133 maximum lower dwells pays the starting collar, pin clearance and the entire first countdown. The resulting real-clock bound is independent of the number of extension deaths and births. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage.EarlyStrip
variable {p : Design} {e : ℝ} {j : Stage p e}
  {o x y : ℤ} {a b t u v w : Time} {i k d : ℕ}
  (r : j.EarlyStrip o a b i)


theorem entry (j : Stage p e) (o : ℤ) (a b : Time) (k : ℕ) :
    first j o a b a k 2953 := by
  intro x v _ start _ _
  apply reserved_start
  change v + _ ≤ _
  have q : 2820 + j.calls x v ≤ 2953 :=
    Nat.add_le_add_left (march_range _).2 _
  have z := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr q) (zero_le : (0:Time) ≤ j.s.high)
  rw [Nat.cast_add,Nat.cast_ofNat,add_mul] at z
  exact (add_le_add_left start _).trans (by unfold margin; rw [add_assoc]; exact add_le_add_right z _)

include r
theorem strip_run (lo : a ≤ v) (hi : v ≤ b) (now : j.beforeCut o x v) :
    Timed j.r j.h a ⟨x,v⟩ 0 2953 :=
  r.run (entry j o a b 0) lo hi now

/-- The only starting assumptions are the early-strip hypotheses.
There is no witness of a path, birth count or universal price input. -/
theorem clock_bound (lo : a ≤ v) (hi : v ≤ b) (now : j.beforeCut o x v) :
    v ≤ a + ((p₁*(headAt j.r j.h ⟨x,v⟩).age.val +
      Seventeen.linkPrice * radius j.r j.h ⟨x,v⟩ + 2953 : ℕ):Time)*j.s.high := by
  obtain ⟨c,size,path⟩ := r.strip_run lo hi now
  have t := Twenty.timeline j.r j.h path
  simp only [Twenty.slope,Twenty.age,Nat.zero_mul,Nat.add_zero] at t
  exact t.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.add_le_add_left size _)) zero_le) _)

theorem ref_clock (lo : a ≤ v) (hi : v < b) :
    Timed j.r j.h a ⟨Nineteen.place j.s o i,v⟩ 0 2953 := by
  have row := j.whole_until r.fund r.inside r.warm r.safe r.low ⟨lo,hi.le⟩
  have lf := Nat.lt_of_succ_lt r.inside.2
  exact r.strip_run lo hi.le ⟨j.row_resident row lf,
    lt_trans (Nat.lt_succ_self _) (whole_early row r.inside lf (r.low _ ⟨lo,hi⟩)),.inr (row.2.2 _ lf).2⟩

end Stage.EarlyStrip
end
end Gacs.Paper.Frontier
