module

public import Gacs.Paper.S10.Computation

/-! §20.2 → §10.16(b). Recenter a short consecutive occupied
dwell as the pair σ₁,σ₂ used in the actual proof. -/

@[expose] public section

namespace Gacs.Paper.Ten

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

variable {S D : Type} {L : Alphabet S D} {B : ℕ} {P : Period}
    {h : History ℤ S} {x y : ℤ} {a u v : Time}

/-- Select a legal special pair through every short dwell.
At zero the first date is the initial occupied letter. At
positive time choose a strictly positive anchor inside the
last constant interval, including when the initial letter was
occupied. The anchor can additionally stay in the original
five-period test range. -/
theorem recenter (seen : a < u+2*P.upper) (on : L.present (h x u))
    (first : switch h x u) (last : Seven.nextSwitch h x u v)
    (shorter : v < u+P.lower) :
    ∃ z, z ≤ u ∧ a ≤ z+2*P.upper ∧ (0 < u → 0 < z) ∧ dates12 L P h x z u v := by
  have hi := shorter.trans_le (add_le_add_right P.ordered _)
  have pos := P.pos.trans_le P.ordered
  rcases first with rfl|⟨c,⟨b,bu,same⟩,diff⟩
  · refine ⟨0,le_rfl,seen.le,fun h => h,?_,on,last,?_⟩
    · rw [ite_eq_left ⟨rfl,on⟩]
    · rw [two_mul]
      exact hi.le.trans (add_le_add_right le_self_add _)
  have up : 0 < u := zero_le.trans_lt bu
  have paid : a-2*P.upper < u := by
    by_cases enough : 2*P.upper ≤ a
    · exact (tsub_lt_iff_right enough).mpr seen
    rwa [tsub_eq_zero_of_le (le_of_not_ge enough)]
  obtain ⟨z,l,zu⟩ := exists_between
    (max_lt (max_lt bu paid) (tsub_lt_self up pos))
  have bz := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt l)
  have positive : 0 < z := zero_le.trans_lt bz
  have range : a ≤ z+2*P.upper :=
    tsub_le_iff_right.mp ((le_max_right _ _).trans ((le_max_left _ _).trans l.le))
  have due : u ≤ z+P.upper := tsub_le_iff_right.mp ((le_max_right _ _).trans l.le)
  have ev : v ≤ z+2*P.upper := by
    rw [two_mul,← add_assoc]
    exact hi.le.trans (add_le_add_left due _)
  refine ⟨z,zu.le,range,fun _ => positive,?_,on,last,ev⟩
  rw [ite_eq_right (fun q => positive.ne' q.1)]
  refine ⟨zu,Or.inr ⟨c,⟨b,bu,same⟩,diff⟩,?_⟩
  rintro t zt (rfl|⟨d,prior,change⟩)
  · exact False.elim (positive.ne' (le_antisymm zt.le zero_le))
  by_contra! before
  have bt := bz.trans zt
  have original : leftValue h x t c := ⟨b,bt,fun r br rt => same r br (rt.trans before)⟩
  exact change ((same t bt before).trans (left_unique original prior))

/-- The anchored pair starts with the same genuine switch,
including the printed special convention at time zero. -/
theorem pair_start (g : dates12 L P h x a u v) :
    a ≤ u ∧ switch h x u := by
  have w := g.1
  split at w
  · rename_i p
    exact ⟨by rw [w,p.1],Or.inl w⟩
  exact ⟨w.1.le,w.2.1⟩

end
end Gacs.Paper.Ten
