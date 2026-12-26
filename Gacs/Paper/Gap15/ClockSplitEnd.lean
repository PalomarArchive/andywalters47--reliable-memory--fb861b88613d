module

public import Gacs.Paper.Gap15.ClockHeight

/-! G · §16.4 → §20.2. When the price at a late interior date runs out, no clock that could have come from the old period can remain high on an intact body. The slope here is that of actual lower switch observations. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}


def splitEnd (s : Level) (b : Time) := b+((splitSpan s+1000000000008:ℕ):Time)*s.high

def newRange (s : Level) := 20000000000000*s.Q

theorem high_prior (h : newRange s ≤ k) :
    priorPhase s a (splitEnd s (a+2820*s.high)) k := by
  have ratio : 2*s.high ≤ 3*s.low := (limits s).2.2.2.2
  have per : s.high ≤ 6*(s.low/4) := by
    calc
      _ = (2*s.high)*(1/2) := by ring
      _ ≤ (3*s.low)*(1/2) := mul_le_mul_of_nonneg_right ratio zero_le
      _ = _ := by ring
  have num : (2820+((splitSpan s+1000000000008:ℕ):Time))*6+1 ≤ (k:Time) := by
    have := (stages s).1
    unfold splitSpan newRange at *
    exact_mod_cast (show (2820+(2000000000000*s.Q+1000000000008))*6+1 ≤ k by omega)
  unfold priorPhase splitEnd
  calc
    _ = a+((2820+((splitSpan s+1000000000008:ℕ):Time))*s.high + s.low/4) := by ring
    _ ≤ a+((2820+((splitSpan s+1000000000008:ℕ):Time))*(6*(s.low/4)) + s.low/4) :=
      add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left per zero_le) le_rfl)
    _ = a+(((2820+((splitSpan s+1000000000008:ℕ):Time))*6+1)*(s.low/4)) := by ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right num zero_le)

theorem after_split (s : Level) (b : Time) :
    b + (splitSpan s:Time)*s.high < splitEnd s b := by
  have pos : 0 < s.high := (limits s).2.2.1.trans_le (limits s).2.2.2.1
  exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (show splitSpan s < splitSpan s+1000000000008 by omega)) pos) _


namespace BodyStrip
variable {j : Stage p e} (s₀ : j.BodyStrip o a b k)

include s₀

theorem end_low (endAt : EarlyStrip.margin j (nearEnd j.s a) = b)
    (high : ¬j.belowAt o k b)
    (r : j.Intact o (nearEnd j.s a) (splitEnd j.s b))
    (lim : b+(splitSpan j.s:Time)*j.s.high < v) (vb : v ≤ splitEnd j.s b)
    (l : n < j.s.Q) :
    (stateRow j.r j.h o v n).age.val < newRange j.s := by
  have lo : nearEnd j.s a ≤ v :=
    (le_self_add.trans endAt.le).trans (le_self_add.trans lim.le)
  have row := r.held _ ⟨lo,vb⟩
  by_contra! bad
  apply lim.not_ge
  apply r.bound (s₀.price_end endAt high) lo vb (x := Nineteen.place j.s o n)
  refine ⟨j.cohort_resident row l,Or.inr (row.2 n l).2,?_⟩
  have re : b = nearEnd j.s a + 2820*j.s.high := endAt.symm
  rw [re] at vb
  simp only [age,zero_mul,add_zero]
  exact (high_prior bad).prev vb rfl

end BodyStrip


end Stage

end
end Gacs.Paper.Frontier
