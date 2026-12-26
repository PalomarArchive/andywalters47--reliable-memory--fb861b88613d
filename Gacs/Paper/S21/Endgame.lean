module

public import Gacs.Paper.S21.Transfer

/-! Consumer B for A. Assemble the
actual read, transfer and persistence
events using the three still-required
color implications on one fixed image. -/

@[expose] public section

namespace Gacs.Paper.SelfOrg

open MeasureTheory Eleven
open scoped Classical ENNReal
noncomputable section

variable {b : Bottom} {c : ℝ} (m : Trial b c) (u : Image b)
    {n t : ℕ} (x : ℤ)

/-- Pathwise color implications may
hold almost surely. They need no extra
independence from past damage tests. -/
theorem with_laws {E V : Set (Sample b)} (h : ∀ᵐ w ∂m.μ, ColorLaws u w)
    (f : ∀ w, ColorLaws u w → w ∈ E → w ∈ V) :
    m.μ.real E ≤ m.μ.real V :=
  ENNReal.toReal_mono (measure_ne_top m.μ V)
    (measure_mono_ae (h.mono (fun w z => f w z)))

/-- The four estimates needed in
§21.4 follow from the local color laws,
the full-line blue lift and the already
proved §10–11 damage estimates. -/
theorem four (a : SelfOrganization m u)
    (h : ∀ᵐ w ∂m.μ, ColorLaws u w) (g : Cutoff b.plan n t) :
    Transfer m.μ b.plan c m.η m.ratio n (wrong b m.msg x t) (F m u x t) (Y m u n x) := by
  refine ⟨?_,?_,terminal_cover m u n x (propagated m u n a),?_⟩
  · have p := (positive b.plan.large m.pos 0).1
    exact (measureReal_mono (μ := m.μ) (fun _ e => read_at m u e)
      (measure_ne_top _ _)).trans ((central m 0 (Ten.point x t)).trans
        (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left p.le (funded_read b.plan 0)) m.ratio_pos.le))
  · intro j l
    have v := sizes b.plan j
    refine (with_laws m u h (fun w z e =>
      trickles m u (x := x) g l (z j m.msg).2 e)).trans ?_
    exact pay_box m _ _ _ _ _ Set.Subset.rfl
      (funded_box b.plan j v.2.2.2.1 v.2.2.2.2.1)
  have v := sizes b.plan n
  refine (with_laws m u h (fun w z e =>
    stays m u (x := x) g (z n m.msg).1 e)).trans ?_
  exact pay_box m _ _ _ _ _ Set.Subset.rfl (funded_box b.plan n v.2.1 v.2.2.1)

def ColorProof (b : Bottom) (c : ℝ) (u : Image b) :=
  ∀ m : Trial b c, SelfOrganization m u ∧ ∀ᵐ w ∂m.μ, ColorLaws u w

/-- The latent input, all allowed
table perturbations and all observation
sites are handled by the same image.
The terminal events have now been
constructed explicitly. -/
theorem last_of_color (h : ColorProof b c u) : LastEstimates b c := by
  intro s η p k q qp qu P e μ r x t n g
  let trial : Trial b c := ⟨s,η,p,k,q,qp,qu,P,e,μ,r⟩
  obtain ⟨l,y⟩ := h trial
  exact ⟨_,_,four trial u x l y g⟩

/-- It suffices for Theorem 3.1 to
realize the one-step color lift and two
tile laws for one family of decoded
histories and one bottom rule. This is
a conditional implication. -/
theorem target_of_color (h : ∀ d : ℝ, 1 < d →
    ∃ g : Bottom, Ready g.plan ∧ ∃ u : Image g, ColorProof g d u) : WideTarget := by
  apply wide_of_last
  intro d k
  obtain ⟨g,l,j,y⟩ := h d k
  exact ⟨g,l,last_of_color j y⟩

end
end Gacs.Paper.SelfOrg
