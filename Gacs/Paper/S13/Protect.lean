module

public import Gacs.Paper.S13.Support

/-! Timed correction of an end segment in a full
colony while the printed stability test holds and other
commands do not overwrite the maintained field.
The healthy segment is required only initially. -/

@[expose] public section

namespace Gacs.Paper.Thirteen

open MeasureTheory Twelve
open scoped Classical ENNReal
noncomputable section

variable {α : Type} {out : Bool} {b : α} {n : ℕ}
  {d D T : Time} {w : Wave α}

def writes (out : Bool) (n : ℕ) (d T : Time) (w : Wave α) :=
  ∀ i, n ≤ i → i < n+healSpan → ∀ t, t ≤ T →
    w t i = w 0 i ∨
      ∃ v, v+d ≤ t ∧ ∃ r, w t i = cellStep out (w v) i r

/-- The supporting cells need no synchronization.
During an interval of local maintenance, a positive
observation-to-write lag gives preservation by induction
through successive strips of time. -/
theorem protected_block (pos : 0 < d) (h : writes out n d T w)
    (initial : block out b n (w 0)) {t : Time} (deadline : t ≤ T) :
    block out b n (w t) := by
  obtain ⟨k,f⟩ := exists_nat_gt (t/d)
  have l : t ≤ after d k := ((div_lt_iff₀ pos).mp f).le
  clear f
  induction k generalizing t with
  | zero =>
    simp [after] at l
    exact l ▸ initial
  | succ k ih =>
    intro i a e
    rcases h i a e t deadline with g|⟨v,u,r,g⟩
    · rw [g]; exact initial i a e
    rw [after_succ] at l
    have c : v ≤ after d k := le_of_add_le_add_right (u.trans l)
    have z : v ≤ T := le_self_add.trans (u.trans deadline)
    rw [g]
    exact block_step (ih z c) a e r

/-- If the first n sites have arbitrary altered fields
and counters but max-depth consecutive cells just beyond
them have the right field and supported counters, then all
n sites hold the right field after 3n fresh-read intervals.
The two explicit update premises are for the intact block
and damaged segment respectively. -/
theorem end_repaired (pos : 0 < d) (h : writes out n d T w)
    (initial : block out b n (w 0)) (run : regularReads out n D T w)
    (size : n < healSpan) {i : ℕ} (l : i < n) {t : Time}
    (spent : after D (3*n) ≤ t) (deadline : t ≤ T) :
    (w t i).field = b :=
  (sweep run size (fun _ _ e => block_start (protected_block pos h initial e)) l.le
    ((after_mono (by omega)).trans spent) deadline).1

/-- At two upper dwell periods per fresh observation,
the cost for even 2Δ damaged sites is less than p₂ lower
dwell periods, hence less than one p₃ growth delay. -/
theorem before_growth (s : Level) (m : ℕ) (small : m ≤ 2*delta) :
    after (2*s.high) (3*m) < after s.low p₂ ∧ after s.low p₂ < after s.low p₃ := by
  obtain ⟨_,_,z,_,h⟩ := limits s
  have n : 3*m ≤ 126 := by unfold delta at small; omega
  constructor
  · apply lt_of_le_of_lt (after_mono n)
    unfold after p₂ healSpan delta p₀
    norm_num
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left h zero_le)
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right (by norm_num) z
  · have e : p₂ < p₃ := by decide
    exact mul_lt_mul_of_pos_right (by exact_mod_cast e) z

end
end Gacs.Paper.Thirteen
