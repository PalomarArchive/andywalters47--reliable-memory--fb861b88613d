module

public import Gacs.Paper.S21.Dynamics

/-! Consumer B. The two fixed damage
rectangles suffice simultaneously for
all tiles of the requested strips. The
guards include the full p₀+3 lookback and guards. -/

@[expose] public section

namespace Gacs.Paper.SelfOrg

open MeasureTheory Eleven
open scoped Classical ENNReal
noncomputable section

variable {b : Bottom} {n t : ℕ} {x y : ℤ} {w : Sample b}

def smallLeft (f : Layout) (n : ℕ) (x : ℤ) :=
  x-(girth:ℤ)*(B f.R (n+1):ℤ)

/-- The clean transfer window protects
every point and time needed to apply
Lemma 21.8 to any requested tile. -/
theorem down_clear (a : |y-x| ≤ (girth:ℤ)*(B b.plan.R n:ℤ))
    (h : clear b n (smallLeft b.plan n x) t ((2*girth+1)*Q b.plan.R n) (lag b.plan n) w) :
    quiet w n y t (field b.plan n)
      ((stay+Twelve.span₀+24)*upper b.plan.R (n+1)) := by
  intro z g r v k
  have u := next_fit n b.plan a g
  rw [abs_le] at u
  have p := (scales_pos b.plan.large (n+1)).1
  refine h z (by unfold smallLeft; omega) ?_ r v ?_
  · have e : (↑((2*girth+1)*Q b.plan.R n:ℕ):ℤ)*B b.plan.R n =
        2*((girth:ℤ)*(B b.plan.R (n+1):ℤ))+(B b.plan.R (n+1):ℤ) := by
      rw [B]
      push_cast
      ring
    rw [e,smallLeft]
    omega
  have e : (stay+Twelve.span₀+24)*upper b.plan.R (n+1) =
      lag b.plan n * upper b.plan.R n := by rw [upper,lag]; ring
  rw [e,Nat.cast_mul] at k
  exact k

/-- The terminal rectangle also
includes all the early times in the
controlled-color definition. -/
theorem top_clear (a : |y-x| ≤ (girth:ℤ)*(B b.plan.R n:ℤ))
    (h : clear b n (leftEdge b.plan n x) t (2*wide b.plan n+1) (back b.plan n) w) :
    quiet w n y t (2*reach b.plan n ((C₂+stay)*hiFactor b.plan.R n))
      ((back b.plan n)*upper b.plan.R n) := by
  intro z g r v k
  have u := top_fit n b.plan a (z := z) (by omega)
  rw [abs_le] at u
  have p := (scales_pos b.plan.large n).1
  refine h z (by unfold leftEdge; omega) ?_ r v ?_
  · have e : (↑(2*wide b.plan n+1:ℕ):ℤ)*B b.plan.R n =
        2*((wide b.plan n:ℤ)*B b.plan.R n) + B b.plan.R n := by
      push_cast
      ring
    rw [e,leftEdge]
    omega
  rwa [Nat.cast_mul] at k

/-- Each earlier observation is
precisely one upper period later than
the observation at the next level. -/
theorem transfer_dates (f : Layout) (j : ℕ) (h : Cutoff f n t) (m : j < n) :
    observe f j t = observe f (j+1) t + stay*upper f.R (j+1) := by
  have l : Monotone (rise f) :=
    monotone_nat_of_le_succ (fun i => by rw [rise_succ]; omega)
  have d := (l (show j+1 ≤ n by omega)).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 1))
  have b := (Nat.mul_le_mul_left stay (by simpa using d)).trans_lt
    ((Nat.mul_le_mul_right _ (by decide : stay ≤ C₂+stay)).trans_lt h.before)
  rw [rise_succ,mul_add] at b
  unfold observe
  rw [rise_succ,mul_add]
  omega

/-- The observation one level up comes after five of its periods. -/
theorem warm_dates (f : Layout) (j : ℕ) (h : Cutoff f n t) (m : j < n) :
    5*upper f.R (j+1) ≤ observe f (j+1) t := by
  have l : Monotone (rise f) :=
    monotone_nat_of_le_succ (fun i => by rw [rise_succ]; omega)
  have d := l (show j+1 ≤ n by omega)
  have b := h.before
  have c : upper f.R (j+1) ≤ rise f (j+1) := by rw [rise_succ]; omega
  unfold observe
  norm_num [C₂,stay,Twelve.span₀] at b ⊢
  omega

end
end Gacs.Paper.SelfOrg
