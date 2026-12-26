module

public import Gacs.Paper.S14.Backup

/-! What the two consecutive reads certify when
(14.1) is used. Distinguish their times from the one
in the conclusion of Lemma 14.18(a). -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

open Ten (Rob)

variable {s : Level} {S D : Type} (M : Rob S D) (F : S → Actor s)
    {h : History ℤ S} {x : ℤ} {t u : Time} {j : Bool}

/-- The backup behind the parent in (14.1) was a
non-dying sibling on a read between one half lower
period and three upper periods before animation. This
does not give a parent-child link at that earlier date. -/
theorem two_reads (p : passed M h) (r : rightConstant h) (f : finiteSwitches h)
    (i : t+M.P.lower/4 ≤ u) (k : u < t+M.P.upper)
    (a : up M h (Ten.shift x j M.B) t)
    (b : observed M h (Ten.shift x j M.B) t) (q : M.P.upper ≤ t)
    (rule : watches M F)
    (l : nonGermLess (view M.L F M.B (atTime h t) x) j)
    (d : adapt (view M.L F M.B (atTime h t) x) j = .animate) :
    ∃ v, v+M.P.lower/2 ≤ u ∧ u < v+3*M.P.upper ∧
      let y := Ten.shift x j M.B
      let z := Ten.shift y j M.B
      (F (h y t)).dying.self = false ∧
      siblings (F (h y v)).toCell (F (h z v)).toCell j ∧
      ¬endCell j (F (h y v)).toHead ∧ (F (h z v)).dying.self = false := by
  obtain ⟨⟨c,_⟩,_,adj⟩ := (animate_iff _ _).mp d
  have g := (location _ _ adj).2.2
  obtain ⟨_,m,n,_⟩ := l
  rw [g] at m n c
  obtain ⟨v,e,z,_,s',h',d'⟩ := backup j M F p r f a b q rule m n
  refine ⟨v,?_,?_,c,s',h',d'⟩
  · rw [show v+M.P.lower/2 = v+M.P.lower/4+M.P.lower/4 by ring]
    exact (add_le_add_left e _).trans i
  · rw [show v+3*M.P.upper = v+2*M.P.upper+M.P.upper by ring]
    exact k.trans (add_lt_add_left z _)

end
end Gacs.Paper.Fourteen
