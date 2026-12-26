module

public import Gacs.Paper.S14.Life

/-! Lemma 14.7, p.132. Test its time estimates
against actual Algorithms 14.2, 14.5 and 14.6 before
invoking the creation argument at later levels. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

/-- A fresh default outgoing request is still off
at two unit updates. It first comes up at call 22.
Thus two upper periods need not suffice. -/
theorem two_calls :
    (launch false (loaded p₀) 2).1 = false ∧
    (launch false (loaded p₀) 21).1 = false ∧
    (launch false (loaded p₀) 22).1 = true := by
  exact ⟨Bool.eq_false_iff.mpr (fun e => (by decide : ¬p₀ ≤ 2) ((request_after _).2.mp e)),
    Bool.eq_false_iff.mpr (fun e => (by decide : ¬p₀ ≤ 21) ((request_after _).2.mp e)),
    (request_after _).2.mpr (by decide)⟩

/-- Even if a fresh live obstacle receives a Die
invocation at every unit update over the entire
printed interval, it has not yet become latent.
This tests the time bound for one subrule only. -/
theorem budget_short :
    tau p₀ 1 + 11*1 = (34:Time) ∧
    iterateDie (fresh p₁) (p₀+1) ≠ none ∧
    iterateDie (fresh p₁) (p₀+1+11) ≠ none ∧
    iterateDie (fresh p₁) 264 = none := by
  rw [purge_cost,Ne,Ne,purge_cost,purge_cost]
  norm_num [tau,p₀]

/-- For any admissible upper to lower ratio at
most 3/2, the printed creation window is still too
short for 264 successive occupied switches with
lower-period spacing, even with an immediate start. -/
theorem short_window {l u : Time} (p : 0 < l) (r : 2*u ≤ 3*l) :
    tau p₀ u+11*u < 263*l := by
  calc
    _ = 17*(2*u) := by norm_num [tau,p₀]; ring
    _ ≤ 17*(3*l) := mul_le_mul_of_nonneg_left r zero_le
    _ = 51*l := by ring
    _ < 263*l := mul_lt_mul_of_pos_right (by norm_num) p

/-- For the last implication of 10.16(f), the
window before a putative creation must exclude all
obstacles and keep its creator through a+5T upper, on a region
which is clear two bodies to either side. -/
theorem final_attempt {S D : Type} {M : Ten.Rob S D} {h : History ℤ S} {x : ℤ}
    {a : Time} (late : 2*M.P.upper ≤ a) (p : passed M h) (c : Ten.clear M.L M.B M.P.upper h x a true)
    (creator : ∃ j, ∀ t, a ≤ t → t ≤ a+5*M.P.upper →
      ∃ z, Ten.bid M.L M.Tr j (h (Ten.shift x j M.B) t) z)
    (free : ∀ t, a ≤ t → t ≤ a+5*M.P.upper →
      ∀ y, 0 < |y-x| → |y-x| < M.B → ¬M.L.present (h y t))
    (region : ∀ y, |y-x| ≤ 2*(M.B:ℤ) → ∀ b, a ≤ b → b ≤ a+3*M.P.upper →
      Ten.clear M.L M.B M.P.upper h y b true) :
    ∃ t, a ≤ t ∧ t ≤ a+5*M.P.upper ∧ M.L.present (h x t) := by
  by_contra! z
  exact p x a .noBirth (by simp) c ⟨late,z,creator,free,region⟩

end
end Gacs.Paper.Fourteen
