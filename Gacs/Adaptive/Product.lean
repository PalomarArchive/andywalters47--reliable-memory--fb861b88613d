module

public import Gacs.Adaptive.First

/-! A pathwise replacement for an adaptive product estimate.
The bound is on the event of successes *with a small realized price*.
It is never the mean product of prices selected in hindsight. -/

@[expose] public section

namespace Gacs.Adaptive
open Strong MeasureTheory
noncomputable section
open scoped Classical

variable {I X : Type} {q N : ℕ} {P : Table q} {S : Finset I} {T : I → Test q}
  {d : ℝ}

def Exclusive (N : ℕ) (S : Finset I) (T : I → Test q) :=
  ∀ h : History q, h.length < N → ∀ i ∈ S, ∀ j ∈ S,
    active (T i) h → active (T j) h → i = j

/-- A fixed capital d finances the whole family. Extra reserves for
zero-price successes cost zero and avoid division by zero. -/
def cover (S : Finset I) (T : I → Test q) (d : ℝ) : Capital q := fun h =>
  d * (∏ i ∈ S, winnings (T i) h) + ∑ i ∈ S, freeWin (T i) h

def cheap (S : Finset I) (T : I → Test q) (d : ℝ) (h : History q) :=
  ∃ c : I → ℝ, (∀ i ∈ S, result (T i) h = some (true,c i)) ∧ (∏ i ∈ S, c i) ≤ d

/-- The initial price is exactly d, regardless of how the individual
prices will be chosen in response to the observations. -/
theorem initial (S : Finset I) (T : I → Test q) (d : ℝ) : cover S T d [] = d := by
  simp [cover,freeWin,winnings,result]

/-- All simultaneous successes with realized product at most d are
paid, including success at price zero. -/
theorem covered (hd : 0 ≤ d) {h : History q} (ok : cheap S T d h) : 1 ≤ cover S T d h := by
  obtain ⟨c,answer,bound⟩ := ok
  have pos (i : I) (hi : i ∈ S) := result_nonneg _ _ (answer i hi)
  have eq : (∏ i ∈ S, winnings (T i) h) = (∏ i ∈ S, c i)⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun i hi => by simp [winnings,answer i hi]
  have nn (i : I) (_ : i ∈ S) : 0 ≤ freeWin (T i) h := by
    unfold freeWin
    split <;> simp
  unfold cover
  rw [eq]
  by_cases ex : ∃ i ∈ S, c i = 0
  · obtain ⟨i,hi,z⟩ := ex
    have one : freeWin (T i) h = 1 := by simp [freeWin,answer i hi,z]
    exact le_add_of_nonneg_of_le (mul_nonneg hd (inv_nonneg.mpr (Finset.prod_nonneg pos)))
      (one ▸ Finset.single_le_sum nn hi)
  · have pc : 0 < ∏ i ∈ S, c i := Finset.prod_pos fun i hi =>
      (pos i hi).lt_of_ne (fun z => ex ⟨i,hi,z.symm⟩)
    refine le_add_of_le_of_nonneg ?_ (Finset.sum_nonneg nn)
    rw [← div_eq_mul_inv,le_div_iff₀ pc,one_mul]
    exact bound

/-- Any finite subcollection of predictable first-hit tests with
disjoint active reveals has a common fair certificate. -/
theorem cover_fair (hd : 0 ≤ d) (valid : ∀ i ∈ S, Valid P N (T i))
    (dis : Exclusive N S T) : Fair P N (cover S T d) := by
  apply plus
  · exact times (fixed hd) (simultaneous (fun i hi => normalized (valid i hi))
      (fun i _ => quiet (T i)) dis) (fun _ _ => Or.inl fun _ => rfl)
  · exact alternatives fun i hi => free_fair (valid i hi)

/-- For the actual synchronous history law, given any past root B,
the mass inside B of simultaneous hits with realized price product
at most d is at most d times the mass of B. The site schedule, waiting
times, eligible sets and costs can all respond to earlier results. -/
theorem adaptive_product {μ : Measure (Path X q)} {v : View X} {a : Word q}
    (run : Runs v P a μ) {p : Plan X q} (fr : Fresh p) {B : Set (Path X q)}
    (hb : Past (p.time []) B) (hd : 0 ≤ d) (valid : ∀ i ∈ S, Valid P N (T i))
    (dis : Exclusive N S T) (E : Set (Path X q)) (me : MeasurableSet E)
    (witness : ∀ h : History q, h.length = N → ∀ w ∈ cell p B h, w ∈ E → cheap S T d h) :
    μ.real (B ∩ E) ≤ μ.real B * d := by
  have b := price run fr hb (cover_fair hd valid dis) E me
    (fun h len w mem hitE => covered hd (witness h len w mem hitE))
  rw [initial] at b
  exact b

end
end Gacs.Adaptive
