module

public import Gacs.Printed.S07.Proposition76

/-! Example 7.5 also admits a literal real-time scan of a held
trajectory. There need not be a first eligible time if the lower
open endpoint already satisfies the test. -/

@[expose] public section

namespace Gacs.Printed.Seven
open Gacs Gacs.Paper

open MeasureTheory ProbabilityTheory
open Gacs.Strong (Word Triple Table Path Past Runs line localRow rowLaw Row mapLaw)
open scoped ENNReal Classical
noncomputable section

variable {q : ℕ} (K : SubsetMap q) (A : Question q) (x : ℤ) (w : Paths q)

def scan (t : Time) :=
  hold w x t ∈ K (triple (atTime (hold w) (t-1)) x)

def realFirst (l r : ℕ) :=
  ∃ t : Time, (l:Time) < t ∧ t ≤ r ∧ scan A.eligible x w t ∧ scan A.desired x w t ∧
    ∀ u : Time, (l:Time) < u → u < t → ¬scan A.eligible x w u

/-- The literal scan is constant between two consecutive integer
dates, with the value at the first integer included. -/
theorem scan_floor {t u : Time} (h : ⌊t⌋₊ = ⌊u⌋₊) :
    scan K x w t ↔ scan K x w u := by
  simp only [scan,hold,triple,atTime,Nat.floor_sub_one,h]

/-- At a positive integer date, the scan is exactly a transition
test on the newly written letter and its actual predecessor triple. -/
theorem scan_succ (n : ℕ) :
    scan K x w (↑(n+1 : ℕ)) ↔ w (n+1) x ∈ K (localRow line w n x) := by
  simp only [scan,hold,triple,atTime,Nat.floor_sub_one,Nat.floor_natCast,
    Nat.add_sub_cancel,localRow,line]

/-- A first positive observation strictly after the left endpoint
must be at an integer date. Any noninteger observation repeats one
from arbitrarily near its left. -/
theorem first_integer {l : ℕ} {t : Time} (lt : (l:Time) < t) (yes : scan K x w t)
    (none : ∀ u : Time, (l:Time) < u → u < t → ¬scan K x w u) : t = ⌊t⌋₊ := by
  have le := Nat.floor_le (zero_le : (0:Time) ≤ t)
  by_contra ne
  obtain ⟨u,h,r⟩ := exists_between (max_lt lt (lt_of_le_of_ne le (Ne.symm ne)))
  have eq : ⌊u⌋₊ = ⌊t⌋₊ := le_antisymm (Nat.floor_mono r.le)
    (Nat.le_floor ((le_max_right _ _).trans h.le))
  exact none u ((le_max_left _ _).trans_lt h) r ((scan_floor K x w eq).mpr yes)

/-- A literal first observation also requires failure of the
eligibility test at the lower endpoint. -/
theorem endpoint_clear {l : ℕ} {t : Time} (lt : (l:Time) < t)
    (none : ∀ u : Time, (l:Time) < u → u < t → ¬scan K x w u) :
    ¬scan K x w l := by
  obtain ⟨u,h,r⟩ := exists_between (lt_min lt (lt_add_one (l:Time)))
  have eq : ⌊u⌋₊ = ⌊(l:Time)⌋₊ := by
    rw [Nat.floor_natCast]
    exact (Nat.floor_eq_iff zero_le).mpr ⟨h.le,r.trans_le (min_le_right _ _)⟩
  exact fun y => none u h (r.trans_le (min_le_left _ _)) ((scan_floor K x w eq).mpr y)

def guarded (V : Rectangle) :=
  firstHit A V ∩ {w | ¬scan A.eligible V.left w V.low}

/-- On integer-ended windows the guarded discrete test is exactly
the literal real-time reading, including empty windows. -/
theorem real_iff (l r : ℕ) : realFirst A x w l r ↔ w ∈ guarded A (col x l r) := by
  constructor
  · rintro ⟨t,lt,tr,hit,win,none⟩
    have eq := first_integer A.eligible x w lt hit none
    have l0 : l < ⌊t⌋₊ := Nat.cast_lt.mp (lt.trans_eq eq)
    have r0 : ⌊t⌋₊ ≤ r := Nat.cast_le.mp (eq.symm.trans_le tr)
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ⌊t⌋₊ ≠ 0)
    have e : t = ↑(n+1 : ℕ) := eq.trans (congrArg Nat.cast hn)
    rw [e] at hit win
    refine ⟨⟨n,?_,⟨(inside_col _ _ _ _).mpr ⟨by omega,by omega⟩,
      (scan_succ A.eligible x w n).mp hit⟩,(scan_succ A.desired x w n).mp win⟩,
      endpoint_clear A.eligible x w lt none⟩
    rintro j hj ⟨insideJ,answerJ⟩
    obtain ⟨jl,_⟩ := (inside_col x l r j).mp insideJ
    exact none (↑(j+1 : ℕ)) (Nat.cast_lt.mpr (by omega))
      ((Nat.cast_lt.mpr (by omega : j+1 < n+1)).trans_eq e.symm)
      ((scan_succ A.eligible x w j).mpr answerJ)
  · rintro ⟨⟨n,wait,⟨mem,hit⟩,win⟩,clear⟩
    obtain ⟨lo,hi⟩ := (inside_col x l r n).mp mem
    refine ⟨↑(n+1 : ℕ),Nat.cast_lt.mpr (by omega),Nat.cast_le.mpr hi,
      (scan_succ A.eligible x w n).mpr hit,(scan_succ A.desired x w n).mpr win,?_⟩
    intro u lu un ask
    have ll : l ≤ ⌊u⌋₊ := Nat.le_floor lu.le
    have nn : ⌊u⌋₊ < n+1 := Nat.cast_lt.mp ((Nat.floor_le zero_le).trans_lt un)
    have up : scan A.eligible x w ⌊u⌋₊ :=
      (scan_floor A.eligible x w (Nat.floor_natCast ⌊u⌋₊)).mpr ask
    rcases ll.eq_or_lt with e | le
    · rw [← e] at up
      exact clear up
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ⌊u⌋₊ ≠ 0)
    rw [hj] at up
    exact wait j (by omega) ⟨(inside_col _ _ _ _).mpr ⟨by omega,by omega⟩,
      (scan_succ A.eligible x w j).mp up⟩

end
end Gacs.Printed.Seven
