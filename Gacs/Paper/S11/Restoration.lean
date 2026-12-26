module

public import Gacs.Paper.S11.Small

/-! Combining (11.8) with the repaired Lemma 10.5.
All rates are calculated from one fixed entrywise noise
level. There is no chosen final height. -/

@[expose] public section

namespace Gacs.Paper.Eleven

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

open Ten (Prices)
open Seven (MarkedRule Paths fair)
open Strong (Table Near)

variable {R : ℕ} [Band R] (r : 23 ≤ R) {η : ℝ} (e : 0 < η) (s : η ≤ threshold R) (n : ℕ)

include r e

/-- The actual space and time ratios in (10.3) fit in the
prescribed price (11.8) with the stated numerical cDam. -/
theorem price_step :
    338^2 * (((size r (n+1)).B:ℝ)/(size r n).B *
      ((size r (n+1)).T/(size r n).T) * error R η n)^2 ≤ error R η (n+1) := by
  have eq : ((size r (n+1)).B:ℝ)/(size r n).B = (Q R n:ℝ) := by
    have h := (scales_pos r n).1
    simp only [size,B,Nat.cast_mul]
    rw [mul_comm,mul_div_cancel_right₀ _ (by positivity)]
  have h : (hiFactor R n:ℝ) ≤ 2*U R n := by exact_mod_cast (large_factors r n).2.2.2
  have b := (positive r e n).1
  rw [eq,true_ratio,error]
  apply le_trans (b := 338^2 * ((Q R n:ℝ)*(2*U R n)*error R η n)^2)
  · gcongr
  · unfold cDam area
    exact le_of_eq (by ring)

def prices (r : 23 ≤ R) (e : 0 < η) (s : η ≤ threshold R) : Prices (scales r) η where
  value := error R η
  initial := rfl
  bounds n := ⟨(positive r e n).1.le,price_small r e s n⟩
  recurrence n := price_step r e n

variable {q : ℕ} {Tr : MarkedRule q} {A : Seven.Wide.Noise (q+1)}
    (h : Seven.Nearby Tr A η) {μ : Measure (Paths (q+1))} [IsProbabilityMeasure μ]
    (law : Seven.Wide.Obeys Strong.line A μ)

include s h law

/-- For every genuine physical trajectory the iterated
damage map obeys all conditional fixed-window products (7.7)
at once, without hypotheses about decoded machine states. -/
theorem restoration :
    Seven.Ordinary (Ten.stack (scales r) Tr (prices r e s)) μ (Seven.filtration (q+1)) :=
  Seven.ordinary law (Ten.stack_paid (scales r) Tr (prices r e s) h e.le)

/-- An arbitrary translate of the central rectangle at
any height has damage probability at most the computed εₖ. -/
theorem any_level (c : Ten.Point) :
    μ (Ten.hits (size r n) (Ten.islands (scales r) Tr n) c) ≤ ENNReal.ofReal (error R η n) :=
  Ten.stack_bound (scales r) Tr (prices r e s) h e.le law n c

/-- The same tests can be chosen by predictable, finite-valued
stopping policies. Disjointness is checked on each path. -/
theorem any_stopped {ι : Type} {J : Seven.Interval} {K : Finset ι}
    {u : ι → ℝ≥0∞}
    (C : ι → Seven.Selector (Seven.filtration (q+1)) J (ℕ × Ten.Point))
    (cap : ∀ i ∈ K, ∀ w, Seven.b (Ten.stack (scales r) Tr (prices r e s))
      ((C i).choose w).1 ≤ u i)
    (sep : ∀ w, Seven.disjointWindows K (fun i => (C i).choose w))
    {H : Set (Paths (q+1))} (known : Seven.earlier (Seven.filtration (q+1)) J.lo H) :
    μ (H ∩ Seven.jointEvent (Ten.stack (scales r) Tr (prices r e s)) K C)
      ≤ μ H * ∏ i ∈ K, u i :=
  Seven.stopped law (Seven.backed_of_paid μ (Ten.stack_paid _ _ (prices r e s) h e.le))
    C cap sep known

end
end Gacs.Paper.Eleven
