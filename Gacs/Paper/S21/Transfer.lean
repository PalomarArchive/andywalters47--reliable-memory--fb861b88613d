module

public import Gacs.Paper.S21.Places

/-! Consumer B. Apply the tile laws
to every required observation with
the exact dates and centers used by
§21.4. Only paths on which these laws
hold enter the deterministic argument. -/

@[expose] public section

namespace Gacs.Paper.SelfOrg

open MeasureTheory Eleven
open scoped Classical ENNReal
noncomputable section

variable {b : Bottom} {c : ℝ} (m : Trial b c) (u : Image b)
    {n t j : ℕ} {x : ℤ} {w : Sample b}

/-- A transition down the hierarchy
loses the desired color only in the
unchanged small-level damage rectangle.
No probability estimate is used here. -/
theorem trickles (h : Cutoff b.plan n t) (l : j < n)
    (k : descends u w m.msg j)
    (e : w ∈ F m u x t (j+1) \ F m u x t j) :
    w ∈ rectangle b j (smallLeft b.plan j x) (observe b.plan j t+6*upper b.plan.R (j+1))
      ((2*girth+1)*Q b.plan.R j) (lag b.plan j) := by
  by_contra d
  apply e.2
  intro y a
  have r := down_clear a (undamaged d)
  have g := transfer_dates b.plan j h l
  rw [g] at r ⊢
  exact k y _ (warm_dates b.plan j h l) r (fun z t' => e.1 z (next_fit j b.plan a t'))

/-- The terminal strip at its earlier
starting date controls the terminal
observation unless the stated larger
window is hit. -/
theorem stays (h : Cutoff b.plan n t)
    (k : lasts u w m.msg n) (e : w ∈ Y m u n x \ F m u x t n) :
    w ∈ rectangle b n (leftEdge b.plan n x) (observe b.plan n t+3*upper b.plan.R n)
      (2*wide b.plan n+1) (back b.plan n) := by
  by_contra d
  apply e.2
  intro y a
  have r := top_clear a (undamaged d)
  have v := dates b.plan n h
  have q : observe b.plan n t ≤ start b.plan n +
      ((C₂+stay)*hiFactor b.plan.R n)*upper b.plan.R n := by
    convert v.2 using 1
    rw [upper]
    ring
  have dated : n = 0 ∨ upper b.plan.R n ≤ start b.plan n := by
    cases n with
    | zero => exact .inl rfl
    | succ n =>
      right
      unfold start
      rw [rise_succ]
      norm_num [C₂,Twelve.span₀]
      omega
  exact k y _ _ _ dated v.1 q r (fun z t' => e.1 z (top_fit n b.plan a t'))

/-- At the original site the only
extra cost is a hit at the bottom date
itself. This includes a corrupted read
even if it leaves no visible cell. -/
theorem read_at (h : w ∈ wrong b m.msg x t ∩ F m u x t 0) :
    w ∈ Ten.hits (Eleven.size b.plan.large 0) (scars b 0) (Ten.point x t) := by
  by_contra z
  apply h.1
  have a := h.2 x (by rw [sub_self,abs_zero]; positivity)
  rw [show observe b.plan 0 t = t by simp [observe,rise]] at a
  apply bottom_read u a
  exact fun q => z ⟨_,⟨⟨le_rfl,lt_add_of_pos_right _
      (by simp [Eleven.size,B])⟩,le_rfl,lt_add_of_pos_right _
        (Eleven.size b.plan.large 0).period⟩,q⟩

end
end Gacs.Paper.SelfOrg
