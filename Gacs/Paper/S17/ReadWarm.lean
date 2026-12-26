module

public import Gacs.Paper.S17.ClearRead

/-! §20.2. The direct lower guard pays both prior dwells of a settled packet without a wider upper test. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

namespace DateProof

/-- Include the four lower dwells behind each checked call
and the three ahead of it. Spatial support is unchanged. -/
theorem past_guard {M : Ten.Rob L.S L.D} (same : M.L = L.L)
    (width : M.B = s.B) (large : M.P.upper = s.high)
    (scale : 4*s.high ≤ s.next.high)
    (e : Twenty.paired r h x a u v) (none : ∀ z, ¬Twenty.smudge s L h x a z)
    (k : ℕ) (loc : k < s.Q) (t : Time) (back : u ≤ t+2*s.high) (stop : t ≤ v) :
    guard M h (Nineteen.place s x k) t true := by
  apply Fourteen.cover
  rintro w low high ⟨z,side,hit⟩
  rw [width] at side
  rw [large] at low high
  rw [same] at hit
  apply none w
  refine ⟨z,test_band loc (y:=Nineteen.place s x k) (by simp) ?_,?_,hit⟩
  · rw [Ten.in_I] at side
    simp only [ite_true] at side
    rw [abs_eq_max_neg]
    omega
  have first := (Twenty.first r h e).1.trans back
  have second : t ≤ a+2*s.next.high := stop.trans e.2.2.2
  refine ⟨first.trans_lt ?_,high.trans ?_⟩
  · calc
      _ < (w+4*s.high)+2*s.high := add_lt_add_left low _
      _ ≤ (w+s.next.high)+s.next.high := add_le_add
        (add_le_add_right scale _)
        ((mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 4) zero_le).trans scale)
      _ = _ := by ring
  calc
    _ ≤ (a+2*s.next.high)+s.next.high := add_le_add second
      ((mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 4) zero_le).trans scale)
    _ = _ := by ring

end DateProof

end
end Gacs.Paper.Frontier
