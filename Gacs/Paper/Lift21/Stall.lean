module

public import Gacs.Paper.Lift21.Discount

/-! C ← 21.11 ← 21.12. Price every stalled history in one strip, for use in the spatial product of the 21.14 induction. -/

@[expose] public section

namespace Gacs.Paper.Lift21

open MeasureTheory Eleven SelfOrg
open scoped Classical ENNReal
noncomputable section

open Seven (Paths Process Region Budget allocated covers pays)
variable {q N : ℕ} {P : Seven.Wide.Noise q} {V : Region}
    {A : Fin N → Fin 4 → Set (Paths q)} {U : Fin N → Fin 4 → Paths q → Region}

def stalled (A : Fin N → Fin 4 → Set (Paths q)) (g : ℕ) : Set (Paths q) :=
  {w | ∃ L : Finset (Fin N), L.card ≤ g ∧ ∀ i, i ∉ L → ∃ j, w ∈ A i j}

/-- In every attempt, only the selected adverse observations demand a payout.
On a stalled path at most g attempts require the half-unit backstop. -/
theorem stall_margin (K : Fin N → Process q)
    {n g : ℕ} {w : Paths q}
    (low : ∀ i, half ≤ K i n w)
    (h : ∀ i, (∃ j, w ∈ A i j) → 1 ≤ K i n w) (a : w ∈ stalled A g) :
    half ^ g ≤ ∏ i, K i n w := by
  obtain ⟨L,sz,e⟩ := a
  calc
    half ^ g ≤ half ^ L.card := pow_le_pow_of_le_one zero_le half_le sz
    _ = ∏ i, if i ∈ L then half else 1 := by
      rw [← Finset.prod_filter (fun i => i ∈ L) (fun _ => half),
        Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const]
    _ ≤ _ := by
      apply Finset.prod_le_prod
      intro i _
      split
      · exact low i
      · rename_i hi
        exact h i (e i hi)

/-- The adverse observations may be chosen at different stopping times.
A product over attempts uses disjointness of the actual allocated draws,
not independence of attempt outcomes. -/
theorem stall_cost {fee : ℝ≥0∞} (charge : fee ≤ ENNReal.ofReal (63/64))
    (f : ∀ i, ∃ D, Budget P V fee D ∧ allocated D (used Finset.univ (U i)) ∧
      (∀ n w, half ≤ D n w) ∧
      ∃ t : ℕ, ∀ k ≥ t, ∀ w, (∃ j, w ∈ A i j) → 1 ≤ D k w)
    (sep : ∀ w i j k l, i ≠ k → Disjoint (U i j w) (U k l w))
    (g : ℕ) : covers P V (stalled A g)
      (ENNReal.ofReal (2^g * (63/64)^N)) := by
  choose D a r low t pay using f
  let W (i) := used Finset.univ (U i)
  have d (w : Paths q) (i k : Fin N) (z : i ≠ k) : Disjoint (W i w) (W k w) := by
    apply Set.disjoint_left.mpr
    rintro p ⟨j,_,pj⟩ ⟨l,_,pl⟩
    exact Set.disjoint_left.mp (sep w i j k l z) pj pl
  have v := (Seven.allocated_product (s := Finset.univ) (R := W)
    (f := D) (p := fun _ => fee) (fun i _ => a i) (fun i _ => r i)
    (fun w i _ k _ => d w i k)).1
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at v
  have m := Seven.multiply (Seven.constant_budget P ∅ (ENNReal.ofReal (2^g))) v
    (by simp)
  rw [Set.empty_union] at m
  let T := Finset.univ.sup t
  have x (i : Fin N) : t i ≤ T := Finset.le_sup (f := t) (Finset.mem_univ i)
  have p : covers P V (stalled A g) (ENNReal.ofReal (2^g) * fee ^ N) := by
    refine ⟨_,m,T,?_⟩
    intro n hn w ha
    have z := stall_margin D (n := n) (fun i => low i n w)
      (fun i => pay i n ((x i).trans hn) w) ha
    have id : ENNReal.ofReal (2^g) * half^g = 1 := by
      unfold half
      rw [ENNReal.ofReal_pow (by norm_num),← mul_pow,
        ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    exact id.ge.trans (mul_le_mul' le_rfl z)
  refine Seven.monotone p (Set.Subset.refl _) (Set.Subset.refl _) ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 63/64)]
  exact mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le charge _)

end
end Gacs.Paper.Lift21
