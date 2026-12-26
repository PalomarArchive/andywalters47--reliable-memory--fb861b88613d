module

public import Gacs.Paper.Gap15.ClockRemainder

/-! G · §16.4 → §20.2. Time remaining through Finish. An old-side call pays its own dwell from a countdown or one tick. A blocked call takes the 66-dwell difference from its actual sibling. No charge assumes a last switching time for the colony. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}


def reserve (s : Level) (a d n : ℕ) :=
  (s.U-a)*132 + (2*s.Q-d)*66 + n

def balance (r : Reader s L U) (h : History ℤ L.S) (endAt : Time) (i : Event) (n : ℕ) :=
  i.t + (reserve s (age r h i 0) (radius r h i) n:Time)*s.high ≤ endAt

namespace balance
theorem move (paid : balance r h b i n) (lag : j.t ≤ i.t+s.high)
    (step : reserve s (age r h j 0) (radius r h j) m + 1 ≤
            reserve s (age r h i 0) (radius r h i) n) :
    balance r h b j m := by
  have p := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr step) (zero_le : (0:Time) ≤ s.high)
  rw [Nat.cast_succ,add_mul,one_mul,add_comm] at p
  exact ((add_le_add_left lag _).trans (by
    rw [add_assoc]
    exact add_le_add_right p _)).trans paid

theorem at_read (paid : balance r h b i n)
    (lag : j.t ≤ i.t+s.high) (live : 1 ≤ n)
    (same : age r h i 0 = age r h j 0) (fixed : radius r h i = radius r h j) :
    balance r h b j 0 :=
  paid.move lag (by rw [same,fixed]; unfold reserve; omega)

theorem count (paid : balance r h b i n) (lag : j.t ≤ i.t+s.high)
    (same : age r h j 0 = age r h i 0) (fixed : radius r h j = radius r h i)
    (tick : m+1 ≤ n) : balance r h b j m :=
  paid.move lag (by rw [same,fixed]; unfold reserve; omega)

theorem tick (paid : balance r h b i n) (lag : j.t ≤ i.t+s.high) (live : 1 ≤ n)
    (more : age r h i 0+1 = age r h j 0) (fixed : radius r h j = radius r h i)
    (loaded : m ≤ p₁) : balance r h b j m := by
  have young : age r h j 0 < s.U := by simp only [age,zero_mul,add_zero]; exact Fin.isLt _
  apply paid.move lag
  rw [fixed]
  change m ≤ 132 at loaded
  unfold reserve
  omega

theorem blocked (paid : balance r h b i 0) (lag : j.t ≤ i.t+s.high)
    (link : DelayLink r h i j 0 0)
    (inside : radius r h j < 2*s.Q)
    (short : m ≤ Seventeen.pause) : balance r h b j m := by
  apply paid.move lag
  have young : age r h j 0 < s.U := by simp only [age,zero_mul,add_zero]; exact Fin.isLt _
  change m ≤ 65 at short
  unfold reserve
  rcases link.2 with ⟨e,h⟩|⟨e,h⟩ <;> omega

end balance

end
end Gacs.Paper.Frontier
