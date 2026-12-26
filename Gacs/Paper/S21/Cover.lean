module

public import Gacs.Paper.S21.Lift

/-! Consumer B, terminal cover Y of
§21.4. Use overlapping checks, one per
body step, so that even a length-B run
straddling a boundary is included. -/

@[expose] public section

namespace Gacs.Paper.SelfOrg

open MeasureTheory Eleven
open scoped Classical ENNReal
noncomputable section

variable {b : Bottom} {c : ℝ} (m : Trial b c) (u : Image b) (n : ℕ) (x : ℤ)

def leftEdge (f : Layout) (n : ℕ) (x : ℤ) := x - (wide f n:ℤ) * B f.R n

def Y : Set (Sample b) :=
  {w | strip u w m.msg n (start b.plan n) x (wide b.plan n)}

def F (t j : ℕ) : Set (Sample b) :=
  {w | strip u w m.msg j (observe b.plan j t) x girth}

/-- A failed test on the terminal
strip forces one of these specific
length-C₁B intervals to fail the blue
germ test. All positions are chosen
independently of the sample. -/
theorem cover :
    (Y m u n x)ᶜ ⊆ ⋃ i ∈ Finset.range (2*wide b.plan n+1),
      poor m u n (leftEdge b.plan n x + i * (B b.plan.R n:ℤ)) := by
  intro w h
  change ¬strip u w m.msg n _ x _ at h
  unfold strip at h
  push Not at h
  obtain ⟨y,k,r⟩ := h
  rw [abs_le] at k
  have p := (scales_pos b.plan.large n).1
  have g : y < leftEdge b.plan n x + (↑(2*wide b.plan n+1:ℕ):ℤ)*B b.plan.R n := by
    unfold leftEdge
    push_cast
    linarith
  obtain ⟨i,q,l,z⟩ := locate p (by unfold leftEdge; omega) g
  refine Set.mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr q,?_⟩
  intro e
  apply r
  refine (e y l ?_).1
  norm_num [C₁,C₂,Twelve.span₀]
  omega

/-- The first estimate at the top
level uses the actual finite count and
the one-interval conclusion of 21.14. -/
theorem terminal_cover (h : probabilistic m u n) :
    m.μ.real (Y m u n x)ᶜ ≤ toll b.plan n * Adaptive.sigma (rate c b.plan) (n+1) := by
  refine (measureReal_mono (cover m u n x) (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  apply le_trans _ (mul_le_mul_of_nonneg_right (funded_cover b.plan n)
    (by unfold Adaptive.sigma; positivity))
  rw [← nsmul_eq_mul]
  apply le_trans (Finset.sum_le_card_nsmul _ _ _ (fun _ _ => one_strip m u n h _))
  rw [Finset.card_range]

end
end Gacs.Paper.SelfOrg
