module

public import Gacs.Strong.Rectangles

/-! For deterministic gates, the conditional rectangle inequality
is exactly the simultaneous-error clause of Definition 2.19 on the
natural filtration. The initial condition is the homogeneous one. -/

@[expose] public section

namespace Gacs.Strong
open MeasureTheory
open scoped Classical
noncomputable section

variable {X : Type} {q : ℕ} {v : View X} {a : Word q}
    {g : Triple q → Word q} {μ : Measure (Path X q)} {ε : ℝ}

def deterministic (g : Triple q → Word q) : Table q where
  entry r y := if y = g r then 1 else 0
  range r y := by split <;> simp
  total r := by simp

def wrong (g : Triple q → Word q) (X : Type) : Mask X q :=
  fun _ r => Finset.univ.erase (g r)

def fault (v : View X) (g : Triple q → Word q) (w : Path X q) (i : X × ℕ) :=
  w (i.2+1) i.1 ≠ g (localRow v w i.2 i.1)

def errors (v : View X) (g : Triple q → Word q) (n : ℕ) (S : Finset X) :=
  {w | ∀ i ∈ S, fault v g w (i,n)}

def Perturbed (v : View X) (g : Triple q → Word q) (a : Word q) (ε : ℝ)
    (μ : Measure (Path X q)) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ w ∂μ, w 0 = fun _ => a) ∧
  ∀ n S H, Past n H → μ.real (H ∩ errors v g n S) ≤ μ.real H * ε ^ S.card

/-- A mask allowing precisely all incorrect symbols expresses the
simultaneous-error event of the tested sites. -/
theorem errors_box (v : View X) (g : Triple q → Word q) (n : ℕ) (S : Finset X) :
    errors v g n S = box v n S (wrong g X) := by
  ext w
  simp [errors,box,wrong,fault]

/-- Under a deterministic transition, every allowed set has mass
zero or one according to whether it contains the prescribed output. -/
theorem deterministic_mass (g : Triple q → Word q) (r : Triple q)
    (B : Finset (Word q)) :
    mass (deterministic g) r B = if g r ∈ B then 1 else 0 := by
  simp [mass,deterministic]

/-- The rectangle bound gives the simultaneous-error bound with
exactly the same conditional failure rate. -/
theorem errors_of_rectangles (h : Rectangles v (deterministic g) a ε μ)
    (h1 : ε ≤ 1) : Perturbed v g a ε μ := by
  let : IsProbabilityMeasure μ := h.1
  refine ⟨h.1,h.2.1,fun n S H hH => ?_⟩
  rw [errors_box]
  refine (h.2.2 n S _ H hH).trans_eq ?_
  simp [price,deterministic_mass,wrong,min_eq_right h1]

/-- Conversely, freeze all the tested triples, charge precisely those
sites for which membership forces an error, and then sum over the
partition. This proves the full rectangle bound at the original rate. -/
theorem rectangles_of_errors (h : Perturbed v g a ε μ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    Rectangles v (deterministic g) a ε μ := by
  let : IsProbabilityMeasure μ := h.1
  refine build_rectangles _ _ _ _ h.2.1 fun n S A H hH z fix => ?_
  let T := S.filter (fun i => g (z i) ∉ A i (z i))
  have sub : H ∩ box v n S A ⊆ H ∩ errors v g n T := by
    rintro w ⟨hw,hb⟩
    refine ⟨hw,fun i hi => ?_⟩
    obtain ⟨hi',miss⟩ := Finset.mem_filter.mp hi
    intro eq
    have good := hb i hi'
    rw [show w (n+1) i = g (localRow v w n i) from eq,fix w hw i hi'] at good
    exact miss good
  refine (measureReal_mono sub).trans ((h.2.2 n T H hH).trans_eq ?_)
  have e : ε ^ T.card = ∏ i ∈ S, price (deterministic g) ε A i (z i) := by
    rw [← Finset.prod_const]
    unfold T
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    rw [price,deterministic_mass]
    by_cases hi : g (z i) ∈ A i (z i)
    · simp [hi,min_eq_left (le_add_of_nonneg_right h0 : 1 ≤ 1 + ε)]
    · simp [hi,min_eq_right h1]
  rw [e]

/-- The two perturbation conventions agree on every deterministic
gate and every admissible probability, including both endpoints. -/
theorem deterministic_iff (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    Rectangles v (deterministic g) a ε μ ↔ Perturbed v g a ε μ :=
  ⟨fun h => errors_of_rectangles h h1,fun h => rectangles_of_errors h h0 h1⟩

/-- Entrywise perturbation of a deterministic gate needs no alphabet
factor. An error is paid for by the deficit on the correct symbol. -/
theorem deterministic_near {Q : Table q} (r : Runs v Q a μ)
    (h : Near (deterministic g) Q ε) (h0 : 0 ≤ ε) :
    Rectangles v (deterministic g) a ε μ := by
  refine table_rectangles r fun z B => ?_
  rw [deterministic_mass]
  by_cases hz : g z ∈ B
  · rw [ite_eq_left hz]
    exact (mass_range _ _ _).2.trans (le_add_of_nonneg_right h0)
  rw [ite_eq_right hz,zero_add]
  have defc := (abs_le.mp (h z (g z))).1
  simp only [deterministic,ite_true] at defc
  have bound : Q.entry z (g z) + mass Q z B ≤ 1 := by
    rw [← show mass Q z (insert (g z) B) = Q.entry z (g z) + mass Q z B from
      Finset.sum_insert hz]
    exact (mass_range Q z _).2
  linarith

end
end Gacs.Strong
