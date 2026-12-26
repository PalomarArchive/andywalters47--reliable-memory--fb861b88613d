module

public import Gacs.Paper.S21.StartupExit

/-! Consumer A, §21.4 pp.218–219.
F i records the color on Iᵢ at vᵢ.
Y is color on the wider terminal strip
at uₙ. Keep the bottom marked-letter
cost separate as failure of a clean read. The three terms
paid by damage are proportional to q, while the terminal
cover retains the original time bound. -/

@[expose] public section

namespace Gacs.Paper.SelfOrg

open MeasureTheory Eleven
open scoped Classical ENNReal
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Layout) (c η q : ℝ) (n : ℕ)

structure Transfer (bad : Set Ω) (F : ℕ → Set Ω) (Y : Set Ω) : Prop where
  read : μ.real (bad ∩ F 0) ≤ q * loss f η 0
  steps : ∀ j < n, μ.real (F (j+1) \ F j) ≤ q * loss f η j
  cover : μ.real Yᶜ ≤ toll f n * Adaptive.sigma (rate c f) (n+1)
  persist : μ.real (Y \ F n) ≤ q * loss f η n

/-- The probability of failure up to
any finite level is bounded by the loss
of the terminal test and the successive
dropouts on the way to the bottom. -/
theorem cascade (F : ℕ → Set Ω)
    (h : ∀ j < n, μ.real (F (j+1) \ F j) ≤ q * loss f η j) :
    μ.real (F 0)ᶜ ≤ μ.real (F n)ᶜ + ∑ j ∈ Finset.range n, q * loss f η j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have sub : (F n)ᶜ ⊆ (F (n+1))ᶜ ∪ (F (n+1) \ F n) := by
      intro w p
      exact (em (w ∈ F (n+1))).elim (fun a => Or.inr ⟨a,p⟩) Or.inl
    have t := (measureReal_mono (μ := μ) sub).trans (measureReal_union_le _ _)
    rw [Finset.sum_range_succ]
    linarith [h n (by omega),ih (fun j l => h j (by omega))]

/-- At the terminal level chosen from
the observation time alone, the four
estimates on pp.217–218 give the exact
strict time bound with one fixed linear
coefficient, including the marked read. -/
theorem accuracy {bad : Set Ω} {F : ℕ → Set Ω} {Y : Set Ω} {t : ℕ}
    (hc : 1 < c) (hf : Ready f) {ε : ℝ} (p : 0 < ε) (e : ε ≤ (limit c f)^2)
    (b : Cutoff f n t) (u : Transfer μ f c (limit c f) (ε/(limit c f)^2) n bad F Y) :
    μ.real bad < (t:ℝ)^(-c) + (2*constant c f/limit c f)*ε := by
  have low : bad ⊆ (F 0)ᶜ ∪ (bad ∩ F 0) :=
    fun w h => (em (w ∈ F 0)).elim (fun l => Or.inr ⟨h,l⟩) Or.inl
  have high : (F n)ᶜ ⊆ Yᶜ ∪ (Y \ F n) :=
    fun w h => (em (w ∈ Y)).elim (fun l => Or.inr ⟨l,h⟩) Or.inl
  have a := (measureReal_mono (μ := μ) low).trans (measureReal_union_le _ _)
  have j := (measureReal_mono (μ := μ) high).trans (measureReal_union_le _ _)
  have charges := (startupExit c f hc hf ε p e).2.2.2 n
  linarith [cascade μ f (limit c f) (ε/(limit c f)^2) n F u.steps,u.read,u.persist,
    u.cover.trans_lt (color_power c f n hc hf b)]

end
end Gacs.Paper.SelfOrg
