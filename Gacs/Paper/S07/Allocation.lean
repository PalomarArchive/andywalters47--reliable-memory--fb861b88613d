module

public import Gacs.Paper.S07.Predictable

/-! Combine certificates for selections that are disjoint on
each path, even though their possible rectangles may overlap.
Only independence in a single fresh row is used here. -/

@[expose] public section

namespace Gacs.Paper.Seven

open MeasureTheory ProbabilityTheory
open Gacs.Strong (Word Triple Table Path Past Runs line localRow rowLaw Row mapLaw)
open Wide (Noise upper Obeys)
open scoped ENNReal Classical
noncomputable section

variable {q : ℕ} {P : Noise q} {V W : Region} {n : ℕ} {F G : Process q}

def restricted (V : Region) (n : ℕ) (f : Draw q → ℝ≥0∞) :=
  ∀ a b, (∀ x ∈ slice V n, a x = b x) → f a = f b

def onRow (F : Process q) (n : ℕ) (w : Paths q) :=
  fun u => F (n+1) (replace n w u)

def allocated (F : Process q) (R : Paths q → Region) :=
  ∀ n w, restricted (R w) n (onRow F n w)

/-- On any given prefix, the worst case of a product of quantities on
disjoint parts of the fresh row is at most the product of worst cases. -/
theorem disjoint_mean (P : Noise q) (z : ℤ → Triple q) {f g : Draw q → ℝ≥0∞}
    (a : restricted V n f) (d : restricted W n g) (dis : Disjoint V W)
    (mf : Measurable f) (mg : Measurable g) :
    upper P z (fun u => f u * g u) ≤ upper P z f * upper P z g :=
  Wide.upper_mul mf mg a d (slices dis n)

/-- Given disjoint allocations at each history, multiplying their
prices gives a budget on the common outer region. The whole charge
can be used as a factor again in a higher-level calculation. -/
theorem multiply_allocated {b c : ℝ≥0∞} {R S : Paths q → Region}
    (a : Budget P V b F) (ar : allocated F R)
    (d : Budget P V c G) (dr : allocated G S)
    (sep : ∀ w, Disjoint (R w) (S w)) :
    Budget P V (b*c) (fun n w => F n w * G n w) ∧
      allocated (fun n w => F n w * G n w) (fun w => R w ∪ S w) := by
  constructor
  · refine ⟨fun n => (a.meas n).mul (d.meas n),fun w => by rw [a.initial,d.initial],?_,?_⟩
    · intro n w v h e
      dsimp only
      rw [a.support n w v h e,d.support n w v h e]
    · intro n w
      have m := disjoint_mean P (localRow line w n) (ar n w) (dr n w) (sep w)
        ((a.meas (n+1)).comp (replace_meas _ _)) ((d.meas (n+1)).comp (replace_meas _ _))
      exact m.trans (mul_le_mul' (a.step _ _) (d.step _ _))
  · intro n w u v e
    exact congrArg₂ (· * ·) (ar n w u v (fun x hx => e x (Or.inl hx)))
      (dr n w u v (fun x hx => e x (Or.inr hx)))

variable {ι : Type} {s : Finset ι} {R : ι → Paths q → Region} {p : ι → ℝ≥0∞}
  {f : ι → Process q}

/-- Every finite product over disjoint random allocations pays
the product of predetermined root prices. The proof multiplies
inside each conditional fresh-row expectation. -/
theorem allocated_product (h : ∀ i ∈ s, Budget P V (p i) (f i))
    (a : ∀ i ∈ s, allocated (f i) (R i))
    (sep : ∀ w, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (R i w) (R j w)) :
    Budget P V (∏ i ∈ s, p i) (fun n w => ∏ i ∈ s, f i n w) ∧
      allocated (fun n w => ∏ i ∈ s, f i n w) (fun w => over s (fun i => R i w)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact ⟨constant_budget _ _ _, fun _ _ _ _ _ => rfl⟩
  | @insert i s hi ih =>
    have top := Finset.mem_insert_self i s
    have mem (j) (hj : j ∈ s) : j ∈ insert i s := Finset.mem_insert_of_mem hj
    obtain ⟨B,D⟩ := ih (fun j hj => h j (mem j hj)) (fun j hj => a j (mem j hj))
      (fun w j hj k hk => sep w j (mem j hj) k (mem k hk))
    have dis (w) : Disjoint (R i w) (over s (fun j => R j w)) := by
      apply Set.disjoint_left.mpr
      rintro z x ⟨j,hj,e⟩
      exact Set.disjoint_left.mp (sep w i top j (mem j hj) (by rintro rfl; contradiction)) x e
    have eq : (fun w => over (insert i s) (fun j => R j w)) =
        fun w => R i w ∪ over s (fun j => R j w) := by
      funext w
      ext z
      simp [over]
    simp only [Finset.prod_insert hi,eq]
    exact multiply_allocated (h _ top) (a _ top) B D dis

end
end Gacs.Paper.Seven
