module

public import Gacs.Paper.S17.SecuredRead

/-! §20.2. Spatial coverage of a complete lower colony from the actual centered pair. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

namespace DateProof

/-- Every age comparison from the first date through the second
uses only lower tests in the charged space and time footprint.
This includes the final three upper dwells beyond the second date. -/
theorem paired_read {M : Ten.Rob L.S L.D} (same : M.L = L.L)
    (width : M.B = s.B) (large : M.P.upper = s.high)
    (scale : 4*s.high ≤ s.next.high)
    (e : Twenty.paired r h x a u v) (window : t ∈ Set.Icc u v)
    {k : ℕ} (clear : ∀ z, z ∈ Ten.I s.B (Nineteen.place s x k) true →
      ∀ w, Ten.active s.next.high a w → h z w ∉ L.L.bad) :
    guard M h (Nineteen.place s x k) t true := by
  apply Fourteen.cover
  rintro w low high ⟨z,side,hit⟩
  rw [width] at side
  rw [large] at low high
  rw [same] at hit
  apply clear z side _ _ hit
  have first := (Twenty.first r h e).1.trans window.1
  have second : t ≤ a+2*s.next.high := window.2.trans e.2.2.2
  refine ⟨(first.trans_lt low).trans_le ?_,high.trans ?_⟩
  · apply add_le_add_right
    rw [two_mul]
    exact scale.trans le_self_add
  calc
    _ ≤ (a+2*s.next.high)+s.next.high := add_le_add second
      ((mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 4) zero_le).trans scale)
    _ = _ := by ring

/-- A clean direct query covers all physical membership and clock reads.
The nine-percent reserved collar is ample at both outer ends. -/
theorem whole_guard {M : Ten.Rob L.S L.D} (same : M.L = L.L)
    (width : M.B = s.B) (large : M.P.upper = s.high)
    (scale : 4*s.high ≤ s.next.high)
    (e : Twenty.paired r h x a u v) (none : ∀ z, ¬Twenty.smudge s L h x a z)
    (k : ℕ) (loc : k < s.Q) (t : Time) (window : t ∈ Set.Icc u v) :
    guard M h (Nineteen.place s x k) t true := by
  apply paired_read same width large scale e window (k:=k)
  intro y hy w active hit
  apply none w
  refine ⟨y,test_band loc (y:=Nineteen.place s x k) (by simp) ?_,active,hit⟩
  rw [Ten.in_I] at hy
  simp only [ite_true] at hy
  rw [abs_eq_max_neg]
  omega

end DateProof

end
end Gacs.Paper.Frontier
