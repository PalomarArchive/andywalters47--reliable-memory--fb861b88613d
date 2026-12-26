module

public import Gacs.Paper.S11.StartupLocal

/-! An extra survivor sees an ordinary lower mark at the very same point.
Assign the point to a fixed cell whose entire support lies inside the
parent using the self inspection. Clipping those supports at zero is
already part of Nested.contained. Add this test to the usual pair test
on the modified stack, with no independence between alternatives. -/

@[expose] public section

namespace Gacs.Paper.Ten
open MeasureTheory
open scoped Classical ENNReal
noncomputable section
open Seven (Paths covers region)

variable {s t : Size} (l : Step s t)

def countBound : ℝ := 169*(l.Q:ℝ)*U s t

theorem cost_eq {a : ℝ} (h : 0 ≤ a) :
    cost l (ENNReal.ofReal a) = ENNReal.ofReal ((countBound l*a)^2) := by
  unfold countBound
  rw [ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity)]
  simp [cost]

variable {k : ℕ} {P : Seven.Wide.Noise k} {D E : Paths k → Marks}
    {a b d : ℝ}

theorem single_step (funded : restores P s E (ENNReal.ofReal a))
    (rate : countBound l*a ≤ d) :
    restores P t E (ENNReal.ofReal d) := by
  intro c
  let cells := (grid l c).filter (fun i => Nested s t i c)
  have each : ∀ i ∈ cells, covers P (region (window s i)) (hits s E i)
      (ENNReal.ofReal a) := fun i _ => funded i
  have sum := Seven.sum (cost := fun _ => ENNReal.ofReal a) each
  refine Seven.monotone sum ?_ ?_ ?_
  · rintro z ⟨i,mem,h⟩
    exact (Finset.mem_filter.mp mem).2.contained h
  · rintro w ⟨p,x,h⟩
    obtain ⟨i,v,u,j⟩ := located l x (inspect_self _ _ _)
    exact ⟨i,Finset.mem_filter.mpr ⟨v,j⟩,p,u,h⟩
  · have bound : (cells.card:ℝ≥0∞) ≤ 169*l.Q*U s t := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (count l c).1
    rw [Finset.sum_const,nsmul_eq_mul]
    apply (mul_le_mul_left bound _).trans
    apply le_trans _ (ENNReal.ofReal_le_ofReal rate)
    unfold countBound
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity)]
    simp

theorem startup_step (ordinary : restores P s E (ENNReal.ofReal a))
    (retained : restores P s D (ENNReal.ofReal b))
    (agree : ∀ w, boot s t (D w) ⊆ lift s t (D w) ∪ E w)
    (bp : 0 ≤ b) (dp : 0 ≤ d)
    (single : countBound l*a ≤ d) (pair : (countBound l*b)^2 ≤ d) :
    restores P t (fun w => boot s t (D w)) (ENNReal.ofReal (d+d)) := by
  have pairs := restore_step l retained ((cost_eq l bp).le.trans (ENNReal.ofReal_le_ofReal pair))
  have singles := single_step l ordinary single
  intro c
  refine Seven.monotone (Seven.either (pairs c) (singles c))
    (Set.union_subset (Set.Subset.refl _) (Set.Subset.refl _)) ?_
    (ENNReal.ofReal_add dp dp).symm.le
  rintro w ⟨p,v,m⟩
  rcases agree w m with h|h
  · exact Or.inl ⟨p,v,h⟩
  · exact Or.inr ⟨p,v,h⟩

end
end Gacs.Paper.Ten
