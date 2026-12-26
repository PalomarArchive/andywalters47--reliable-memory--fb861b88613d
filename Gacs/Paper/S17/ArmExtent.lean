module

public import Gacs.Paper.S17.ArmRoute

/-! G → local attribution. A 10⁷Q upper-dwell history reaches less than four percent of the colony width by member animations. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

def reachSpan (s : Level) : Time := 10000000*(s.Q:Time)*s.high

/-- Even the local search leaves the required age margin
at the corrected end of growth. -/
theorem inside_full (s : Level) : reachSpan s + 6*s.high ≤ attribSpan s := by
  have size := (stages s).1
  have p : 10000000*s.Q+6 ≤ attribUnits*s.Q := by
    rw [show attribUnits=846302829 by decide]
    omega
  calc
    _ = ((10000000*s.Q+6:ℕ):Time)*s.high := by unfold reachSpan; push_cast; ring
    _ ≤ ((attribUnits*s.Q:ℕ):Time)*s.high :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr p) zero_le
    _ = _ := by
      unfold attribSpan attribUnits destruction tau
      push_cast
      ring

/-- Convert the measured release time into a distance.
The clock ratio and all rounding slack are explicit. -/
theorem paid_distance (elapsed : (m:Time)*(growDelay*s.low) ≤ reachSpan s) :
    25*(healSpan+m) ≤ s.Q := by
  have ratio := (limits s).2.2.2.2
  have q : 44100 ≤ s.Q := by
    have r := s.plan.large
    have dv : 210 ∣ s.plan.R := dvd_trans (dvd_mul_right _ _) s.plan.aligned
    have bound := Nat.le_of_dvd (by omega : 0 < s.plan.R) dv
    exact (Nat.pow_le_pow_left bound 2).trans
      (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ s.n+2))
  have p : 2*m*growDelay ≤ 30000000*s.Q := by
    apply (Nat.cast_le (α:=Time)).mp
    apply le_of_mul_le_mul_right _ (limits s).2.2.1
    push_cast
    calc
      _ = 2*((m:Time)*(growDelay*s.low)) := by ring
      _ ≤ 2*reachSpan s := mul_le_mul_of_nonneg_left elapsed zero_le
      _ = 10000000*(s.Q:Time)*(2*s.high) := by unfold reachSpan; ring
      _ ≤ 10000000*(s.Q:Time)*(3*s.low) := mul_le_mul_of_nonneg_left ratio zero_le
      _ = _ := by ring
  rw [show growDelay = 423150816 by decide] at p
  rw [show healSpan = 43 by decide]
  omega

/-- For an observation no more than reachSpan after the
opening, the old site cannot lie outside the four-percent strip. -/
theorem Return.inside {P : Set ℤ} (k : Return p P a o x b)
    (length : b ≤ a+reachSpan s) :
    25*|k.old.x-x| ≤ (s.next.B:ℤ) := by
  have e := paid_distance (le_of_add_le_add_left (k.expenditure.1.trans length))
  have pos := Nat.mul_le_mul_right s.B e
  calc
    _ ≤ 25*(((healSpan+k.paid*healSpan:ℕ):ℤ)*s.B) :=
      mul_le_mul_of_nonneg_left k.expenditure.2 (by decide)
    _ ≤ _ := by
      rw [← mul_assoc,(limits s).1]
      exact_mod_cast pos

/-- The four-percent scan therefore always ends at an
undisplaced ancestral member, never a spatial exit. -/
theorem rooted (law : Protocol p)
    (clk : ClearClock p Gap15.Boundary.clearDelay) (orders : germOrders A)
    (scan : ∀ y, 25*|y-x| ≤ (s.next.B:ℤ) → Column A y a b)
    (mem : belonging A o x b) (l : a ≤ b) (elapsed : b ≤ a+reachSpan s) :
    ∃ k : Return p {y | 25*|y-x| ≤ (s.next.B:ℤ)} a o x b,
      Column.unbroken A k.old.x a k.old.t := by
  have lag := elapsed.trans (add_le_add_right
    (le_self_add.trans (inside_full s) : reachSpan s ≤ attribSpan s) _)
  have slack := law.table.budget.safeAge
    (show budgetJ s ≤ splitYears + 2*lossJ s by unfold lossJ; omega)
  obtain ⟨k⟩ := trace law clk orders (P:={y | 25*|y-x| ≤ (s.next.B:ℤ)}) scan
    mem l le_rfl (within_J lag) slack
  exact ⟨k,k.stop (k.inside elapsed)⟩

end
end Gacs.Paper.Seventeen.Locus
