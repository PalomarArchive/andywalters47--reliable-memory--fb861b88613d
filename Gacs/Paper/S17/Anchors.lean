module

public import Gacs.Paper.S17.Screen

/-! Lemma 17.2(4). From an intact old colony, two protected
columns and the initially retained observations, derive the
interpolation condition needed by the physical joining proof. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {v w : Beam s} {T N : ℕ}

/-- Wall-clock projections from the common disturbance time to
the arrival of Freeze imply both call inequalities for a protected
pair, including a stale read taken no later than the switch. -/
theorem common_time (r : PreMark s) (a b : Time) (read : ℕ → ℕ)
    (window : b ≤ a+64*s.high)
    (ticks : ∀ i, i < r.n → ∃ t, a+(↑(read i - 1:ℕ):Time)*s.low ≤ t ∧
      t+(↑(r.n-1-i:ℕ):Time)*s.low ≤ b)
    (total : a+(↑(r.n-1:ℕ):Time)*s.low ≤ b) :
    (∀ i, i < r.n → read i+r.n ≤ i+2*pause-1) ∧ r.n < p₁ := by
  constructor
  · intro i u
    obtain ⟨t,d,e⟩ := ticks i u
    have g : (↑((read i-1)+(r.n-1-i):ℕ):Time)*s.low ≤ 64*s.high := by
      rw [Nat.cast_add,add_mul]
      apply le_of_add_le_add_left (a := a)
      rw [← add_assoc]
      exact ((add_le_add_left d _).trans e).trans window
    have h := delay_budget s _ _ g
    omega
  have g := delay_budget s (r.n-1) 0 (by
    rw [Nat.add_zero]
    exact le_of_add_le_add_left (total.trans window))
  have : 2*pause ≤ p₁ := by decide
  omega

structure Anchorage (v w : Beam s) where
  lower : PreMark s
  upper : PreMark s
  near : PreMark s
  same : Overlap upper near
  endOfLow : line v 0 v.d = before lower lower.n
  endOfHigh : line w 0 w.d = -before upper upper.n
  shortLow : lower.n < p₁
  old : ℕ → Cell s
  lift : ℕ → ℤ
  j : Bool
  n : ℕ
  length : n + 2 = v.d+1+w.d
  clocks : ∀ i, i ≤ n → represents (old i) (lift i)
  aligned : ∀ i, i < n → Matched (old i) (old (i+1)) j
  links : ∀ i, i < n → siblings (old i) (old (i+1)) j
  shortest : ∀ i, i < n → |2*(lift (i+1) - lift i)| < s.U
  far : height (old 0) (lift 0) = before lower 0
  link1 : before near 0 = height (old n) (lift n) + 1 ∨
    height (old n) (lift n) = before near 0 + 1
  link2 : before upper 0 = before near 0 + 1 ∨ before near 0 = before upper 0 + 1
  reserve1 : before near 0 = height (old n) (lift n) + 1 → pause ≤ (near.count 0).val
  reserve2 : before upper 0 = before near 0 + 1 → pause ≤ (upper.count 0).val

/-- The retained end ages really have enough slack for
interpolation. The high end may have moved and no equality with
its old value is required. -/
theorem enough (p : Anchorage v w) : available v w := by
  have grow : ∀ i, i ≤ p.n → height (p.old i) (p.lift i) ≤
      height (p.old 0) (p.lift 0) + (i:ℤ) := by
    intro i
    induction i with
    | zero => intro; omega
    | succ i ih =>
      intro k
      have z := ih (by omega)
      have u := abs_lt.mp (p.shortest i k)
      have h := joined_height (p.aligned i k) (p.clocks i (by omega)) (p.clocks _ k)
        u.1 u.2.le (p.links i k)
      omega
  have y := ceiling p.upper p.near p.same _ p.link2 p.link1 p.reserve2 p.reserve1
  have g := grow p.n le_rfl
  have b := (one_rise p.lower p.shortLow p.lower.n le_rfl).1
  have x := p.length
  unfold available
  rw [p.endOfHigh,p.endOfLow]
  rw [p.far] at g
  omega

/-- The actual finite rule restores the contact edge and both
shoulders under the pre-mark and frozen-read conditions. -/
theorem repair_contact (h : Pairing v w T N) (r : Anchorage v w)
    (a : 2*v.d*T ≤ N) (b : 2*w.d*T ≤ N) : ∃ t, t ≤ N ∧ sewn v w t :=
  close h (enough r) a b

end
end Gacs.Paper.Seventeen
