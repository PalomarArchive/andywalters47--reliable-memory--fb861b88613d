module

public import Gacs.Paper.S14.Parent

/-! Lemmas 14.6 and 14.18 compared to the
hypotheses of 10.16(e). These are statements about
support of the tests, not counterexamples to the
lemmas for valid trajectories. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Alphabet Period I)

variable {B : ℕ} {x y : ℤ} {a u v : Time} {S D : Type}
    {L : Alphabet S D} {h : History ℤ S} {P : Period}

/-- A radius two interval about x contains the
direct regions of all aligned cells through the
second neighbor in either direction. -/
theorem direct_in (d : |y-x| ≤ 2*(B:ℤ)) : I B y false ⊆ I B x true := by
  intro z l
  rw [Ten.in_I] at l ⊢
  simp only [abs_le,Bool.false_eq_true,ite_false,ite_true] at d l ⊢
  omega

/-- The same region does not contain the full
neighbor region of even the first parent. -/
theorem indirect_out (p : 0 < B) (j : Bool) :
    ¬I B (Ten.shift x j B) true ⊆ I B x true := by
  cases j
  · intro sub
    have g := sub (show Ten.lo B (x-B) true ∈ I B (Ten.shift x false B) true by
      simp [Ten.lo,I,Ten.hi,Ten.pad,Ten.shift]; omega)
    simp [I,Ten.lo,Ten.pad] at g
    omega
  · intro sub
    have g := sub (show Ten.hi B x true ∈ I B (Ten.shift x true B) true by
      simp [Ten.lo,I,Ten.hi,Ten.pad,Ten.shift]; omega)
    exact lt_irrefl _ g.2

/-- Every anchor whose second switch is v tests
past v, at least through v+T upper. -/
theorem extends_past (z : Ten.dates12 L P h x a u v) :
    v < v+P.upper ∧ Ten.active P.upper a (v+P.upper) := by
  have p := P.pos.trans_le P.ordered
  have av : a ≤ v := by
    have q := z.1
    split at q
    · rename_i e; rw [e.1]; exact zero_le
    · exact (q.1.trans z.2.2.1.1).le
  refine ⟨lt_add_of_pos_right _ p,?_,?_⟩
  · exact av.trans_lt ((lt_add_of_pos_right _ p).trans_le le_self_add)
  · rw [show a+3*P.upper = a+2*P.upper+P.upper by ring]
    exact add_le_add_left z.2.2.2 _

/-- In particular the rule's clean anchor cannot
be justified by checking any rectangle ending at v
alone, regardless of its start date. -/
theorem rectangle_out (p : 0 < B) (z : Ten.dates12 L P h x a u v) (r : Time) :
    ¬Seven.region (Ten.W B P.upper x a true) ⊆ I B x true ×ˢ Set.Ioc r v := by
  intro sub
  have e := extends_past z
  have q := sub ((Ten.in_W).mpr ⟨Ten.center_in p x true,zero_le.trans_lt e.1,e.2⟩)
  exact e.1.not_ge q.2.2

/-- At unit dwell, an observation three quarters
of the way through meets the quarter-period condition
in (e) but misses the half-period cutoff of 14.18. -/
theorem quarter_only :
    let r : Time := 3/4
    0 < r ∧ r+1/4 ≤ 1 ∧ ¬r+1/2 ≤ 1 := by norm_num

end
end Gacs.Paper.Fourteen
