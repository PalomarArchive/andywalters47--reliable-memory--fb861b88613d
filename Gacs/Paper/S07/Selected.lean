module

public import Gacs.Paper.S07.Insurance

/-! Repair of Proposition 7.11 in the discrete case. A price
chosen before seeing the path pays for a stopped test with a
possibly random lower price. These charges may be multiplied
over any finite family of pathwise disjoint choices. -/

@[expose] public section

namespace Gacs.Paper.Seven

open MeasureTheory ProbabilityTheory
open Gacs.Strong (Word Triple Table Path Past Runs line localRow rowLaw Row mapLaw)
open Wide (Noise upper Obeys)
open scoped ENNReal Classical
noncomputable section


variable {q : ℕ} {P : Noise q} {α ι : Type} {V : Region} {μ : Measure (Paths q)}
    {T : Tests (Paths q) α} {J : Interval} {s : Finset ι} {p : ι → ℝ≥0∞}

/-- A budget on a fixed region uses only its fresh draws. -/
theorem fixed_allocation {d : ℝ≥0∞} {F : Process q} (B : Budget P V d F) :
    allocated F (fun _ => V) := by
  intro n w u v eq
  refine B.support n _ _ (fun j h => (old w u h).trans (old w v h).symm) ?_
  intro x hx
  rw [new,new,eq x hx]

/-- All deterministic disjoint-window estimates persist in the
presence of the null exceptions of (7.13). -/
theorem ordinary_of_backed [IsProbabilityMeasure μ] (r : Obeys line P μ)
    (h : backed P μ T) : Ordinary T μ (filtration q) := by
  intro u ι s C time sep H known
  choose F B pay using h
  let V := over s (fun i => region (C i).2)
  have incl (i) (hi : i ∈ s) : region (C i).2 ⊆ V := fun _ hz => ⟨i,hi,hz⟩
  have a := allocated_product (s := s) (R := fun i _ => region (C i).2)
    (p := fun i => b T (C i).1) (f := fun i => F (C i))
    (fun i hi => widen (B (C i)) (incl i hi)) (fun i _ => fixed_allocation (B (C i)))
    (fun _ => sep)
  have d := wins_product (s := s) (A := fun i => g T (C i)) (f := fun i => F (C i))
    (fun i _ => pay (C i))
  apply conditional_ae r ⟨_,a.1,d⟩ _ known
  rintro z ⟨i,hi,l⟩
  exact time i hi z l

/-- On the selected success event the activated account pays
at every sufficiently late date. The finite range supplies a
common deadline and a single null set. -/
theorem activated_wins (S : Selector (filtration q) J α) (d : ℝ≥0∞)
    {F : Condition α → Process q} (pays : ∀ c, wins μ (F c) (g T c)) :
    wins μ (activated S d F) {w | w ∈ g T (S.choose w)} := by
  unfold wins at pays
  choose N h using pays
  obtain ⟨m,upper⟩ := (S.finite.image N).bddAbove
  refine ⟨max m (⌊J.hi⌋₊+1),?_⟩
  have a : ∀ᵐ w ∂μ, ∀ c ∈ Set.range S.choose, w ∈ g T c → ∀ n ≥ N c, 1 ≤ F c n w :=
    (ae_ball_iff S.finite.countable).mpr fun c _ => h c
  filter_upwards [a] with w all
  intro member n hn
  have low := (max_le_iff.mp hn)
  have act : ready S n w := (S.lies w).2.trans_lt (Nat.lt_of_floor_lt low.2)
  rw [activated,ite_eq_left act]
  exact all _ ⟨w,rfl⟩ member n ((upper ⟨_,⟨w,rfl⟩,rfl⟩).trans low.1)

/-- The selected tests need only be disjoint on each individual
path. Each one can have its own interval and a deterministic
upper bound on the cost of any of its possible choices. -/
theorem selected_product (h : backed P μ T) (I : ι → Interval)
    (C : ∀ i, Selector (filtration q) (I i) α)
    (cap : ∀ i ∈ s, ∀ w, b T ((C i).choose w).1 ≤ p i)
    (sub : ∀ i ∈ s, ∀ w, region ((C i).choose w).2 ⊆ V)
    (sep : ∀ w, disjointWindows s (fun i => (C i).choose w)) :
    insured P μ V {w | ∀ i ∈ s, w ∈ g T ((C i).choose w)} (∏ i ∈ s, p i) := by
  choose F B pay using h
  have a := fun i hi => activate (C i) (p i) F (p := fun c => b T c.1)
    B (cap i hi) (sub i hi)
  have bgt := allocated_product (s := s) (R := fun i w => region ((C i).choose w).2)
    (p := p) (f := fun i => activated (C i) (p i) F)
    (fun i hi => (a i hi).1) (fun i hi => (a i hi).2) sep
  exact ⟨_,bgt.1,wins_product (A := fun i => {w | w ∈ g T ((C i).choose w)})
    (fun i _ => activated_wins (C i) (p i) pay)⟩

/-- With prepaid upper prices, the desired conditional product
inequality holds on the primitive discrete PCA for systems of
finite-valued disjoint selectors at real stopping times. -/
theorem stopped [IsProbabilityMeasure μ] (r : Obeys line P μ)
    (h : backed P μ T) (C : ι → Selector (filtration q) J α)
    (cap : ∀ i ∈ s, ∀ w, b T ((C i).choose w).1 ≤ p i)
    (sep : ∀ w, disjointWindows s (fun i => (C i).choose w))
    {H : Set (Paths q)} (known : earlier (filtration q) J.lo H) :
    μ (H ∩ jointEvent T s C) ≤ μ H * ∏ i ∈ s, p i := by
  let V : Region := {z | J.lo ≤ z.2}
  have sub (i) (_ : i ∈ s) (w) : region ((C i).choose w).2 ⊆ V := fun z hz =>
    ((C i).lies w).1.trans ((C i).future w z hz).1
  exact conditional_ae r (selected_product h (fun _ => J) C cap sub sep) (fun _ hz => hz) known

end
end Gacs.Paper.Seven
