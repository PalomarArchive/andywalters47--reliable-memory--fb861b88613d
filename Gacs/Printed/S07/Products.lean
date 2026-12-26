module

public import Gacs.Printed.S07.Composition

/-! §7.1. Disjoint certificates suffice for all the fixed-window
requirements, including the dummy and killer types. -/

@[expose] public section

namespace Gacs.Printed.Seven
open Gacs Gacs.Paper

open MeasureTheory ProbabilityTheory
open Gacs.Strong (Word Triple Table Path Past Runs line localRow rowLaw Row mapLaw)
open scoped ENNReal Classical
noncomputable section

variable {q : ℕ} {P : Table q} {V W : Region} {b c : ℝ≥0∞}
  {D E : Set (Paths q)} {ι α : Type}

/-- A test that never succeeds has a zero-price certificate. -/
theorem impossible (P : Table q) (V : Region) (b : ℝ≥0∞) : covers P V ∅ b :=
  ⟨_,constant_budget P V b,0,fun _ _ _ h => False.elim h⟩

/-- Paying one unit always suffices for an arbitrary test. -/
theorem automatic (P : Table q) (V : Region) (D : Set (Paths q)) : covers P V D 1 :=
  ⟨_,constant_budget P V 1,0,fun _ _ _ _ => le_rfl⟩

/-- Widening a region and weakening the event and price requirements
preserve a certificate. -/
theorem monotone (a : covers P V D b) (v : V ⊆ W) (e : E ⊆ D) (h : b ≤ c) :
    covers P W E c := by
  obtain ⟨F,A,N,pay⟩ := a
  have t := combine (widen A v) (constant_budget P W (c-b))
  rw [Set.union_self,add_tsub_cancel_of_le h] at t
  refine ⟨_,t,N,fun n l w hw => ?_⟩
  exact (pay n l w (e hw)).trans le_self_add

/-- A disjoint pair of certificates covers simultaneous success at
the product price. -/
theorem both (a : covers P V D b) (d : covers P W E c) (dis : Disjoint V W) :
    covers P (V ∪ W) (D ∩ E) (b*c) := by
  obtain ⟨F,A,N,pay⟩ := a
  obtain ⟨G,B,M,win⟩ := d
  refine ⟨_,multiply A B dis,max N M,fun n h w hw => ?_⟩
  exact one_le_mul_of_one_le_of_one_le (pay n (le_max_left _ _ |>.trans h) w hw.1)
    (win n (le_max_right _ _ |>.trans h) w hw.2)

/-- A sum of prices pays for either event, without disjointness. -/
theorem either (a : covers P V D b) (d : covers P W E c) :
    covers P (V ∪ W) (D ∪ E) (b+c) := by
  obtain ⟨F,A,N,pay⟩ := a
  obtain ⟨G,B,M,win⟩ := d
  refine ⟨_,combine A B,max N M,fun n h w hw => ?_⟩
  rcases hw with l | r
  · exact (pay n (le_max_left _ _ |>.trans h) w l).trans le_self_add
  · exact (win n (le_max_right _ _ |>.trans h) w r).trans le_add_self

variable {s : Finset ι} {regions : ι → Region} {events : ι → Set (Paths q)}
  {cost : ι → ℝ≥0∞}

def over (s : Finset ι) (V : ι → Region) : Region := {z | ∃ i ∈ s, z ∈ V i}

/-- For any finite set of pairwise disjoint windows, all the tests
are paid simultaneously at the product price. -/
theorem product (each : ∀ i ∈ s, covers P (regions i) (events i) (cost i))
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (regions i) (regions j)) :
    covers P (over s regions) {w | ∀ i ∈ s, w ∈ events i} (∏ i ∈ s, cost i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; apply automatic
  | @insert i s hi ih =>
    have li (j) (hj : j ∈ s) : j ∈ insert i s := Finset.mem_insert_of_mem hj
    have top := Finset.mem_insert_self i s
    have tail := ih (fun j hj => each j (li j hj))
      (fun j hj k hk => sep j (li j hj) k (li k hk))
    have dis : Disjoint (regions i) (over s regions) := by
      apply Set.disjoint_left.mpr
      rintro z inI ⟨j,hj,inJ⟩
      exact Set.disjoint_left.mp (sep i top j (li j hj) (by rintro rfl; contradiction)) inI inJ
    rw [Finset.prod_insert hi]
    apply monotone (both (each i top) tail dis) _ _ le_rfl
    · rintro z (h | ⟨j,hj,mem⟩)
      · exact ⟨i,top,h⟩
      · exact ⟨j,li j hj,mem⟩
    · exact fun _ h => ⟨h i top,fun j hj => h j (li j hj)⟩

/-- A fixed finite list of alternatives can be funded before
any of them are tested. -/
theorem sum (each : ∀ i ∈ s, covers P (regions i) (events i) (cost i)) :
    covers P (over s regions) {w | ∃ i ∈ s, w ∈ events i} (∑ i ∈ s, cost i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.notMem_empty,false_and,exists_false,Set.ofPred_false]; apply impossible
  | @insert i s hi ih =>
    have li (j) (hj : j ∈ s) : j ∈ insert i s := Finset.mem_insert_of_mem hj
    have top := Finset.mem_insert_self i s
    have tail := ih (fun j hj => each j (li j hj))
    rw [Finset.sum_insert hi]
    apply monotone (either (each i top) tail) _ _ le_rfl
    · rintro z (h | ⟨j,hj,mem⟩)
      · exact ⟨i,top,h⟩
      · exact ⟨j,li j hj,mem⟩
    · rintro w ⟨j,hj,mem⟩
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact Or.inl mem
      · exact Or.inr ⟨j,h,mem⟩

def paid (P : Table q) (T : Tests (Paths q) α) :=
  ∀ i V, covers P (region V) (T.event i V) (T.bound i)

/-- The dummy and killer clauses of (7.6) are compatible with
local certificates without any extra funding. -/
theorem all_paid {T : Tests (Paths q) α} (h : paid P T) (c : Condition α) :
    covers P (region c.2) (g T c) (Seven.b T c.1) := by
  rcases c with ⟨(_|_|i),V⟩
  · exact impossible _ _ _
  · exact automatic _ _ _
  · exact h i V

/-- The printed disjoint-window estimate (7.7) follows for every
collection of tests with local certificates, after any earlier event. -/
theorem ordinary {μ : Measure (Paths q)} [IsProbabilityMeasure μ]
    (r : PCA P (canonical μ) (natural ℤ q))
    {T : Tests (Paths q) α} (h : paid P T) : Ordinary T μ (natural ℤ q).know := by
  intro u ι s C time sep H known
  have p := product (s := s) (regions := fun i => region (C i).2)
    (events := fun i => g T (C i)) (cost := fun i => Seven.b T (C i).1)
    (fun i _ => all_paid h (C i)) sep
  apply conditional r p (together_meas T s C) _ known
  rintro z ⟨i,hi,inV⟩
  exact time i hi z inV

end
end Gacs.Printed.Seven
