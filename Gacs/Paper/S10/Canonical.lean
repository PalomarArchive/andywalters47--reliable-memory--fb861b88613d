module

public import Gacs.Paper.S10.Restoration
public import Gacs.Paper.S07.Lift

/-! The restoration expansion of Lemma 10.5 as (7.13)
with the actual lower tests and selector dates. Interior
supports only. For clipped supports see restore_step. -/

@[expose] public section

namespace Gacs.Paper.Ten

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

open Seven (Expansion Paths Call)

variable {s t : Size} (l : Step s t) {c : Point}

def pick (i : Fin (pairs l c).card) : Point × Point :=
  ((pairs l c).equivFin.symm i).val

/-- Every enumerated pair consists of two nested disjoint windows. -/
theorem pick_ok (i : Fin (pairs l c).card) : suitable s t c (pick l i) :=
  (Finset.mem_filter.mp ((pairs l c).equivFin.symm i).property).2

variable (inside : interior t c) {Ω : Type} (A : Seven.Clock Ω)

def calls (i : Fin (pairs l c).card) (j : Fin 2) : Call A (window t c) Point :=
  if j = 0 then call A (pick_ok l i).1 inside else call A (pick_ok l i).2.1 inside

def expansion : Expansion A (window t c) Point where
  n := (pairs l c).card
  k _ := 2
  term := calls l inside A
  disjoint i w := by
    intro j _ k _ diff
    change Fin 2 at j k
    have d := windows_disjoint (pick_ok l i).2.2
    by_cases h : j = 0
    · have f : k = 1 := by omega
      subst j k
      exact d
    · have f : k = 0 := by omega
      have h1 : j = 1 := by omega
      subst j k
      exact Disjoint.symm d

variable [MeasurableSpace Ω] {D : Ω → Marks} (h : Observations s D) {e : ℝ≥0∞}
  (unit : e ≤ 1)

/-- A selected pair sees every surviving upper damage hit. -/
theorem detected {w : Ω} (win : hit t c (lift s t (D w))) :
    w ∈ Seven.detected (restoration s D h e unit) (expansion l inside A) := by
  obtain ⟨d,f,g,r⟩ := bridge l win
  let i := (pairs l c).equivFin ⟨d,f⟩
  have key : pick l i = d := by simp only [pick,i,Equiv.symm_apply_apply]
  refine ⟨i,?_⟩
  change ∀ j : Fin 2, w ∈ Seven.g (restoration s D h e unit)
    ((calls l inside A i j).select.choose w)
  intro j
  by_cases b : j = 0
  · rw [calls,ite_eq_left b]
    simpa [call,Seven.fixed,Seven.g,restoration,key,hits] using g
  · rw [calls,ite_eq_right b]
    simpa [call,Seven.fixed,Seven.g,restoration,key,hits] using r

/-- Both child restoration calls use exactly the same fixed price. -/
theorem constant_price (i : Fin (pairs l c).card) (j : Fin 2) (w : Ω) :
    Seven.b (restoration s D h e unit) ((calls l inside A i j).select.choose w).1 = e := by
  unfold calls
  by_cases b : j = 0
  · rw [ite_eq_left b]
    rfl
  · rw [ite_eq_right b]
    rfl

/-- The enumeration's two-factor invoice is the sum in pair_cost. -/
theorem invoice (c : Point) (e : ℝ≥0∞) :
    (∑ _ : Fin (pairs l c).card, ∏ _ : Fin 2, e) ≤ cost l e := by
  simpa only [Fin.prod_univ_two,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    using pair_cost l c e

/-- The selection, payment and disjointness clauses of §7.3
hold for every interior window, even before taking expectations. -/
theorem expansion_prepaid {q : ℕ} {D' : Paths q → Marks} (h' : Observations s D')
    (μ : Measure (Paths q)) {d : ℝ≥0∞} (rate : cost l e ≤ d) :
    Seven.prepaid (restoration s D' h' e unit) (expansion l inside (Seven.filtration q)) μ
      (hits t (fun w => lift s t (D' w)) c) d := by
  refine ⟨Filter.Eventually.of_forall (fun _ hw => detected l inside _ h' unit hw),
    fun _ _ => e,fun i j w => (constant_price l inside _ h' unit i j w).le,?_⟩
  exact (invoice l c e).trans rate

end
end Gacs.Paper.Ten
