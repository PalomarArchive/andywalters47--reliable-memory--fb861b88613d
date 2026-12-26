module

public import Gacs.Paper.S17.Shield

/-! Lemma 17.2(4). The exposed boundary may move within the scar.
To hold a far endpoint one only needs two intact old links on the
way to the scar. There is no condition on the letters in the scar. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} (r m : PreMark s)

structure Overlap (r m : PreMark s) where
  front : Bool
  reads : ℕ → ℕ
  visible : ∀ i, i < r.n →
    (r.seen i).adjacent front ∧ (r.seen i).side front = (m.seen (reads i)).center ∧
      Matched (r.seen i).center (m.seen (reads i)).center front
  past : ∀ i, i < r.n → reads i ≤ m.n
  span : ∀ i, i < r.n → reads i + r.n ≤ i + 2*pause - 1
  calls : r.n < p₁

/-- In the absence of slack on two consecutive links, a fresh
advance from the second column arrives too late to enable a
second advance before the freeze barrier. -/
theorem stopped (k : Overlap r m) (z : before r 0 = before m 0 + 1)
    (a : pause ≤ (r.count 0).val) (b : pause ≤ (m.count 0).val) :
    before r r.n = before r 0 := by
  apply pinned r _ a
  intro i g l
  have u := k.span i g
  have t : k.reads i < (m.count 0).val := by
    have : pause = 65 := rfl
    omega
  obtain ⟨ad,q,d⟩ := k.visible i g
  have w := protected_prefix m (k.past i g) t
  have e : before r i = before m (k.reads i) + 1 := by
    rw [w,protected_prefix r g.le (by
      have e := k.span 0 (by omega)
      have : pause = 65 := rfl
      omega),z]
  exact blocked _ rfl q ad d (r.fit i g.le) (m.fit _ (k.past i g)) e

/-- The maximum possible age at the retained high endpoint is
bounded by the old height two links toward the seam plus two.
On unsaturated links a single unanticipated advance is paid
by their old slack. -/
theorem ceiling (k : Overlap r m) (h : ℤ)
    (q : before r 0 = before m 0 + 1 ∨ before m 0 = before r 0 + 1)
    (p : before m 0 = h + 1 ∨ h = before m 0 + 1)
    (a : before r 0 = before m 0 + 1 → pause ≤ (r.count 0).val)
    (b : before m 0 = h + 1 → pause ≤ (m.count 0).val) :
    before r r.n ≤ h + 2 := by
  have x := one_rise r k.calls r.n le_rfl
  rcases q with q|q
  · rcases p with p|p
    · rw [stopped r m k q (a q) (b p)]
      omega
    omega
  omega

/-- The geometric duration needed by the barrier fits two pauses,
including two sampling endpoints and the full 3/2 dwell ratio. -/
theorem delay_budget (s : Level) (a b : ℕ)
    (h : (↑(a+b:ℕ):Time)*s.low ≤ 64*s.high) :
    a+b+2 < 2*pause := by
  have l := (limits s).2.2
  have u : (↑(a+b:ℕ):Time)*s.low ≤ 96*s.low := by
    apply le_trans h
    have t := mul_le_mul_of_nonneg_left l.2.2 (show (0:Time) ≤ 32 by positivity)
    convert t using 1 <;> ring
  have t : (↑(a+b:ℕ):Time) ≤ 96 := (mul_le_mul_iff_left₀ l.1).mp u
  have g : a+b ≤ 96 := by exact_mod_cast t
  norm_num [pause,p₁,p₀]
  omega

end
end Gacs.Paper.Seventeen
