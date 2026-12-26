module

public import Gacs.Paper.S11.Medium
public import Gacs.Paper.S12.Timing
public import Gacs.Adaptive.Scales
public import Gacs.Strong.Paths

/-! Consumer A, the uniform time bound
of Theorem 3.1. Pages 217–219 on the
infinite line. Index n means k=n+1.
All times here use bottom ticks. -/

@[expose] public section

namespace Gacs.Paper.SelfOrg

open MeasureTheory Eleven
open scoped Classical ENNReal
noncomputable section

/-- The first colony may arise anywhere in 78 colonies on each side of the target, instead of 25 as printed: one side of
the hole of the start must have room for the whole walk of a germ in 21.10, in both directions. -/
def C₂ : ℕ := 78*(Twelve.span₀+3)+2
def C₁ : ℕ := 2*(3*C₂/2)+1
def cost : ℕ := 10^12
/-- Upper periods between the strip at one level and the strip below it. The arms sweep
each gap in one of them, and a run of replacements next to the site is over by then. -/
def stay : ℕ := 170
/-- Half width of the strip checked at each level, in bodies of that level. -/
def girth : ℕ := 8700

variable (f : Layout) (n : ℕ)

def rise : ℕ := ∑ j ∈ Finset.range n, upper f.R (j+1)
def start : ℕ := C₂ * rise f n
def observe (t : ℕ) : ℕ := t - stay * rise f n
def meets (t : ℕ) := t ≤ (C₂+stay) * rise f (n+1)

/-- The accumulated time charge goes
up by the actual upper period of the
next level. -/
theorem rise_succ : rise f (n+1) = rise f n + upper f.R (n+1) :=
  Finset.sum_range_succ _ _

/-- Time charged so far covers at
least one tick per level, and at most
twice the current upper period. -/
theorem rise_bounds : n ≤ rise f n ∧ rise f n ≤ 2*upper f.R n := by
  induction n with
  | zero => simp [rise]
  | succ n ih =>
    rw [rise_succ]
    have p := (scales_pos f.large (n+1)).2.2
    have q := large_factors f.large n
    have r := Nat.mul_le_mul_left (upper f.R n) (show 2 ≤ hiFactor f.R n by omega)
    change upper f.R n * 2 ≤ upper f.R (n+1) at r
    omega

structure Cutoff (f : Layout) (n t : ℕ) : Prop where
  before : (C₂+stay) * rise f n < t
  after : meets f n t

/-- At every positive observation
time there is a finite first crossing
in the infinite hierarchy. -/
theorem cutoff (t : ℕ) (p : 0 < t) : ∃ m, Cutoff f m t := by
  have h : ∃ m, meets f m t :=
    ⟨t,(Nat.le_succ _).trans ((rise_bounds f (t+1)).1.trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < C₂+stay)))⟩
  refine ⟨Nat.find h,?_,Nat.find_spec h⟩
  generalize e : Nat.find h = i
  cases i with
  | zero => simpa [rise] using p
  | succ i => exact lt_of_not_ge (Nat.find_min h (by omega : i < Nat.find h))

/-- Each earlier level has positive
remaining time. The terminal interval
fits the propagation window on p.218. -/
theorem dates {t : ℕ} (h : Cutoff f n t) :
    start f n < observe f n t ∧
    observe f n t ≤ start f n + (C₂+stay)*upper f.R (n+1) := by
  have e := h.before
  have g := h.after
  rw [meets,rise_succ,mul_add] at g
  unfold start observe
  rw [add_mul] at e
  rw [add_mul _ _ (rise f n)] at g
  omega

/-- The comparison with time charges
the corrected (11.18) and the sum of
earlier periods, even at level one. -/
theorem time_bound {t : ℕ} (a : funded f) (b : 2*(C₂+stay) ≤ f.R) (h : Cutoff f n t) :
    t ≤ f.R ^ ((n+1)*(n+6)+1) := by
  have m := (rise_bounds f (n+1)).2.trans (Nat.mul_le_mul_left _ (upper_period f (n+1) a))
  calc
    t ≤ (C₂+stay) * (2 * f.R ^ ((n+1)*(n+6))) := h.after.trans (Nat.mul_le_mul_left _ m)
    _ ≤ _ := by
      rw [← mul_assoc,mul_comm _ 2,pow_succ']
      exact Nat.mul_le_mul_right _ b

end
end Gacs.Paper.SelfOrg
