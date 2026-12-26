module

public import Gacs.Paper.S20.High

/-! G §16.4 → §20.2. Reserve the remaining March time at each real switch. This pays the actual lag of a delayed observation. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

/-- A zeroed pending timer spends one call reloading. -/
def marchLeft (w : Counter p₁) : ℕ := if w.val = 0 then p₁+1 else w.val

theorem march_range (w : Counter p₁) :
    1 ≤ marchLeft w ∧ marchLeft w ≤ p₁+1 := by
  have := w.isLt
  unfold marchLeft
  split <;> omega

/-- A charged alternate path ending at this actual event. -/
def Timed (r : Reader s L U) (h : History ℤ L.S) (a : Time) (i : Event) (k d : ℕ) :=
  ∃ c ≤ d, Twenty.Route r h a i k c

/-- At a commitment, cover every later observation of the same
age and radius until the countdown would expire. The upper end
is open because the successor can commit at that very time. -/
def Reserved (r : Reader s L U) (h : History ℤ L.S) (a : Time)
    (i : Event) (k d n : ℕ) :=
  ∀ q : Event, q.x = i.x → age r h q k = age r h i k → radius r h q = radius r h i →
    i.t ≤ q.t → q.t < i.t + (n:Time)*s.high → Timed r h a q k d

/-- Before the observation window, or just after a charged
exception, buy the entire current countdown directly. -/
theorem reserved_start (h₀ : i.t + (n:Time)*s.high ≤ a+(d:Time)*s.high) :
    Reserved r h a i k d n :=
  fun q _ _ _ _ f => ⟨d,le_rfl,.base q k d (f.le.trans h₀)⟩

theorem Reserved.at_time (paid : Reserved r h a i k d n)
    (same : q.x = i.x) (ag : age r h q k = age r h i k) (rad : radius r h q = radius r h i)
    (first : i.t ≤ q.t) (last : q.t < i.t + s.high) (live : 1 ≤ n) :
    Timed r h a q k d := by
  apply paid q same ag rad first
  exact last.trans_le (add_le_add_right
    (le_mul_of_one_le_left' (show (1:Time) ≤ n by exact_mod_cast live)) _)

/-- A non-advancing switch that spends its timer requires no
blocker or debit. The input timer may have been zero. -/
theorem Reserved.count (paid : Reserved r h a i k d n)
    (same : j.x = i.x) (ag : age r h j k = age r h i k) (rad : radius r h j = radius r h i)
    (first : i.t ≤ j.t) (last : j.t ≤ i.t + s.high) (dec : m+1 ≤ n) :
    Reserved r h a j k d m := by
  intro q site level dist l f
  refine paid q (site.trans same) (level.trans ag) (dist.trans rad) (first.trans l) ?_
  have le := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr dec) (zero_le : (0:Time) ≤ s.high)
  rw [Nat.cast_succ,add_mul,one_mul,add_comm] at le
  exact f.trans_le ((add_le_add_left last _).trans (by
    rw [add_assoc]
    exact add_le_add_right le _))

/-- Reading the blocker may precede the commit by nearly H.
Only 65 further calls are licensed after that commit. -/
theorem reserve_lag (first : j.t < i.t+s.high) (rem : m ≤ Seventeen.pause) :
    j.t+(m:Time)*s.high ≤ i.t+(linkPrice:Time)*s.high := by
  have g := (Nat.add_le_add_right rem 1).trans charge_read.1.le
  have le := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr g) (zero_le : (0:Time) ≤ s.high)
  rw [Nat.cast_succ,add_mul,one_mul,add_comm] at le
  exact (add_le_add_left first.le _).trans (by rw [add_assoc]; exact add_le_add_right le _)

end
end Gacs.Paper.Frontier
