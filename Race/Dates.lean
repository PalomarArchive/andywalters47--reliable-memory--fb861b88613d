module

public import Race.Ascent

/-! The calendar of a block: how many rounds each scale has, and when they are. -/

@[expose] public section

namespace Gacs.Paper.Race.Dates

/-- Rounds of the scale i. The scales 2ρ with ρ ≤ q have rounds which are paid for one by one, the more the lower the scale. -/
def many (q C i : ℕ) : ℕ := if i % 2 = 0 ∧ i/2 ≤ q then C*(q-i/2+1) else 1

/-- Time spent before the scale i, in rounds of the scale 0. -/
def spent (q C i : ℕ) : ℕ := ∑ j ∈ Finset.range i, many q C j*2^j

variable {q C : ℕ}

theorem many_even {ρ : ℕ} (h : ρ ≤ q) : many q C (2*ρ) = C*(q-ρ+1) := by
  unfold many
  rw [Nat.mul_div_cancel_left _ two_pos,ite_eq_left ⟨by omega,h⟩]

theorem many_high {ρ : ℕ} (h : q < ρ) : many q C (2*ρ) = 1 := by
  unfold many
  rw [Nat.mul_div_cancel_left _ two_pos,ite_eq_right (by omega)]

theorem many_odd (ρ : ℕ) : many q C (2*ρ+1) = 1 := by unfold many; rw [ite_eq_right (by omega)]

theorem many_pos (hC : 0 < C) (i : ℕ) : 0 < many q C i := by unfold many; split <;> positivity

theorem spent_succ (i : ℕ) : spent q C (i+1) = spent q C i+many q C i*2^i := Finset.sum_range_succ _ _

theorem spent_mono {i j : ℕ} (h : i ≤ j) : spent q C i ≤ spent q C j :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem spent_two (ρ : ℕ) : spent q C (2*(ρ+1)) = spent q C (2*ρ) + many q C (2*ρ)*4^ρ + 2*4^ρ := by
  rw [show 2*(ρ+1) = 2*ρ+1+1 by ring,spent_succ,spent_succ,many_odd,pow_succ,pow_mul]
  norm_num; ring

theorem spent_low (ρ : ℕ) (h : ρ ≤ q+1) : spent q C (2*ρ) ≤ 4^ρ + C*((q+2-ρ)*4^ρ) := by
  induction ρ with
  | zero => simp [spent]
  | succ ρ ih =>
    have := ih (by omega)
    rw [spent_two,many_even (by omega)]
    obtain ⟨d,rfl⟩ : ∃ d, q = ρ+d := ⟨q-ρ,by omega⟩
    rw [show ρ+d+2-ρ = d+2 by omega] at this
    rw [show ρ+d-ρ+1 = d+1 by omega,show ρ+d+2-(ρ+1) = d+1 by omega,pow_succ]
    have e : C*((d+2)*4^ρ)+C*(d+1)*4^ρ ≤ C*((d+1)*(4^ρ*4)) := by
      have : (d+2)*4^ρ+(d+1)*4^ρ ≤ (d+1)*(4^ρ*4) := by nlinarith [Nat.zero_le (d*4^ρ)]
      calc _ = C*((d+2)*4^ρ+(d+1)*4^ρ) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ this
    omega

theorem spent_le (ρ : ℕ) : spent q C (2*ρ) ≤ 4^ρ + 4*(C*4^q) := by
  rcases le_or_gt ρ (q+1) with h|h
  · refine (spent_mono (by omega : 2*ρ ≤ 2*ρ)).trans ((spent_low ρ h).trans ?_)
    have : (q+2-ρ)*4^ρ ≤ 4*4^q := by
      induction ρ with
      | zero =>
        have : ∀ n : ℕ, n+2 ≤ 4*4^n := fun n => by
          induction n with
          | zero => norm_num
          | succ n ih => rw [pow_succ]; omega
        simpa using this q
      | succ ρ ih =>
        -- the largest value is at ρ = q+1
        obtain ⟨d,rfl⟩ : ∃ d, q = ρ+d := ⟨q-ρ,by omega⟩
        rw [show ρ+d+2-(ρ+1) = d+1 by omega]
        have : ∀ n : ℕ, n+1 ≤ 4^n := fun n => by
          induction n with
          | zero => norm_num
          | succ n ih => rw [pow_succ]; omega
        calc (d+1)*4^(ρ+1) ≤ 4^d*4^(ρ+1) := Nat.mul_le_mul_right _ (this d)
          _ = 4*4^(ρ+d) := by ring
    calc _ ≤ 4^ρ + C*(4*4^q) := Nat.add_le_add_left (Nat.mul_le_mul_left _ this) _
      _ = _ := by ring
  · obtain ⟨d,rfl⟩ : ∃ d, ρ = q+1+d := ⟨ρ-(q+1),by omega⟩
    induction d with
    | zero =>
      have := spent_low (C:=C) (q+1) (le_refl (q+1))
      rw [show q+2-(q+1) = 1 by omega,one_mul,pow_succ] at this
      simp only [add_zero,pow_succ] at *
      linarith
    | succ d ih =>
      rcases Nat.eq_zero_or_pos d with rfl|pos
      · have := spent_low (C:=C) (q+1) (le_refl (q+1))
        rw [show q+2-(q+1) = 1 by omega,one_mul] at this
        rw [show q+1+(0+1) = q+1+1 by omega,spent_two,many_high (by omega)]
        have e : C*4^(q+1) = 4*(C*4^q) := by ring
        rw [e] at this
        have : 4^(q+1+1) = 4*4^(q+1) := by ring
        omega
      · have := ih (by omega)
        rw [show q+1+(d+1) = q+1+d+1 by omega,spent_two,many_high (by omega)]
        have : 4^(q+1+d+1) = 4*4^(q+1+d) := by ring
        omega

/-- The date of the round a of the scale i, when the first round begins at t. -/
noncomputable def date (q C : ℕ) (t : ℝ) (i a : ℕ) : ℝ := t + 13602*(spent q C i + a*2^i)

theorem date_zero (t : ℝ) : date q C t 0 0 = t := by simp [date,spent]

theorem date_succ (t : ℝ) (i a : ℕ) : date q C t i (a+1) = date q C t i a + 13602*2^i := by unfold date; push_cast; ring

theorem date_next (t : ℝ) (i : ℕ) : date q C t (i+1) 0 = date q C t i (many q C i) := by
  unfold date; rw [spent_succ]; push_cast; ring

theorem date_from (t : ℝ) (i a : ℕ) : t ≤ date q C t i a := by
  unfold date
  have : (0:ℝ) ≤ 13602*(spent q C i + a*2^i) := by positivity
  linarith

theorem date_mono {t : ℝ} {i a b : ℕ} (h : a ≤ b) : date q C t i a ≤ date q C t i b := by
  unfold date
  have : (a:ℝ)*2^i ≤ b*2^i := mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
  linarith

theorem date_scale {t : ℝ} {i j a b : ℕ} (h : i < j) (ha : a ≤ many q C i) : date q C t i a ≤ date q C t j b := by
  refine (date_mono ha).trans ?_
  rw [←date_next]
  refine le_trans ?_ (date_mono (Nat.zero_le b))
  unfold date
  have : (spent q C (i+1):ℝ) ≤ spent q C j := by exact_mod_cast spent_mono h
  push_cast; linarith

/-- All rounds below the scale 2r take little time. -/
theorem date_le {t : ℝ} {i a r : ℕ} (h : i < 2*r) (ha : a ≤ many q C i) (small : C*4^q ≤ 4^r) : date q C t i a ≤ t + 68010*4^r := by
  refine (date_scale (b:=0) h ha).trans ?_
  unfold date
  have : (spent q C (2*r):ℝ) ≤ 5*4^r := by
    have := spent_le (q:=q) (C:=C) r
    exact_mod_cast (by omega : spent q C (2*r) ≤ 5*4^r)
  push_cast; linarith

theorem date_le' {t : ℝ} {r : ℕ} (small : C*4^q ≤ 4^r) : date q C t (2*r) 0 ≤ t + 68010*4^r := by
  unfold date
  have : (spent q C (2*r):ℝ) ≤ 5*4^r := by
    have := spent_le (q:=q) (C:=C) r
    exact_mod_cast (by omega : spent q C (2*r) ≤ 5*4^r)
  push_cast; linarith

end Gacs.Paper.Race.Dates
#print axioms Gacs.Paper.Race.Dates.date_le
