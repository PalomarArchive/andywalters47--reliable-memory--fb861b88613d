module

public import Gacs.Paper.S13.Donor

/-! A stable interval for the corrected reading of
13.2. D bounds the time to an update based on a fresh
view. This allows both unequal update times and delay
between observation and write. Coordinates start at
either end, increasing into the colony. -/

@[expose] public section

namespace Gacs.Paper.Thirteen

open MeasureTheory Twelve
open scoped Classical ENNReal
noncomputable section

abbrev Wave (α : Type) := Time → ℕ → Track α

variable {α : Type} {out : Bool} {n : ℕ} {D T : Time} {w : Wave α}

def regularReads (out : Bool) (n : ℕ) (D T : Time) (w : Wave α) :=
  ∀ i < n, ∀ u t, u+D ≤ t → t ≤ T →
    ∃ v ∈ Set.Icc u t, w t i = cellStep out (w v) i True

def support (out : Bool) (b : α) (x : Track α) :=
  x.field = b ∧ (x.seen (!out)).val = healSpan

def after (D : Time) (m : ℕ) : Time := m*D

/-- One additional opportunity costs D units. -/
theorem after_succ (D : Time) (m : ℕ) : after D (m+1) = after D m + D := by
  unfold after; push_cast; ring

/-- The time budget grows with the number of
opportunities. -/
theorem after_mono {m k : ℕ} (h : m ≤ k) : after D m ≤ after D k :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast h) zero_le

/-- After i+1 fresh reads the outward counter of
site i cannot exceed i+1. No assumption is made on
the original field values or counters. -/
theorem drained (run : regularReads out n D T w) {i : ℕ} (l : i < n)
    {t : Time} (a : after D (i+1) ≤ t) (e : t ≤ T) :
    ((w t i).seen out).val ≤ i+1 := by
  rw [after_succ] at a
  obtain ⟨v,⟨p,q⟩,r⟩ := run i l _ _ a e
  rw [r]
  apply limit_out
  intro b
  have k : i-1 < i := by omega
  have h := drained run (k.trans l)
    (show after D (i-1+1) ≤ v from (after_mono (by omega : i-1+1 ≤ i)).trans p)
    (q.trans e)
  omega
termination_by i

/-- Once the first n outward counters have drained,
a supported donor one step further in repairs the
field on the next fresh read. -/
theorem bring (run : regularReads out n D T w) (size : n < healSpan)
    {b : α} {i : ℕ} (l : i < n) {u : Time} (a : after D n ≤ u)
    (donor : ∀ t, u ≤ t → t ≤ T → support out b (w t (i+1)))
    {t : Time} (p : u+D ≤ t) (e : t ≤ T) :
    (w t i).field = b := by
  obtain ⟨v,⟨y,z⟩,r⟩ := run i l _ _ p e
  have x := z.trans e
  have d := donor v y x
  have lim : ∀ k < n, ((w v k).seen out).val < healSpan := by
    intro k h
    exact lt_of_le_of_lt (drained run h ((after_mono h).trans (a.trans y)) x)
      (lt_of_le_of_lt h size)
  rw [r,inward out (w v) i (lim i l) (fun _ => lim _ (by omega)) d.2]
  exact d.1

/-- A second fresh read brings the counter to its
cap. The field is then a donor for its next neighbor. -/
theorem reinforce (run : regularReads out n D T w) (size : n < healSpan)
    {b : α} {i : ℕ} (l : i < n) {u : Time} (a : after D n ≤ u)
    (donor : ∀ t, u ≤ t → t ≤ T → support out b (w t (i+1)))
    {t : Time} (p : u+D+D ≤ t) (e : t ≤ T) :
    support out b (w t i) := by
  obtain ⟨v,⟨y,z⟩,r⟩ := run i l _ _ p e
  have first : u ≤ u+D := le_self_add
  have d := donor v (first.trans y) (z.trans e)
  have g := bring run size l a donor y (z.trans e)
  refine ⟨bring run size l a donor ((add_le_add_left first _).trans p) e,?_⟩
  rw [r]
  apply step_seen
  · simp [onSide]
  · simp [sides,g,d.1]
  · simpa [sides] using d.2

/-- Arbitrary corruption of a short end segment is
removed by 3n fresh-read intervals. The hypothesis at n
is a single persistent source, just outside the segment. -/
theorem sweep (run : regularReads out n D T w) (size : n < healSpan)
    {b : α} (seed : ∀ t, after D n ≤ t → t ≤ T → support out b (w t n))
    {i : ℕ} (l : i ≤ n) {t : Time} (a : after D (n+2*(n-i)) ≤ t) (e : t ≤ T) :
    support out b (w t i) := by
  by_cases h : i = n
  · subst i; exact seed _ ((after_mono (by omega)).trans a) e
  · have k : i+1 ≤ n := by omega
    have d : n-(i+1) < n-i := by omega
    have recStep := fun (v : Time) (r : after D (n+2*(n-(i+1))) ≤ v) (q : v ≤ T) =>
      sweep run size seed k r q
    rw [show n+2*(n-i) = n+2*(n-(i+1))+1+1 by omega,after_succ,after_succ] at a
    exact reinforce run size k (after_mono (by omega)) recStep a e
termination_by n-i

end
end Gacs.Paper.Thirteen
