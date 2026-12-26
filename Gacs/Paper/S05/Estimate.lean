module

public import Gacs.Paper.S05.Events

/-! Gács §5.3, equation (5.10), pp. 46–47. The bounds
work even with outer measure for the window events.
Each trajectory above the bottom one is obtained using
the simulation, with unchanged law on the same sample
space. No independence of level failures is used. -/

@[expose] public section

namespace Gacs.Paper
open MeasureTheory
open Gacs.Strong (Word read)
noncomputable section

variable {cap : ℕ → ℕ} {H : Hierarchy (Letters cap)}
    {A : Amplifier cap} {C : CodeComplex H 2} {ρ : ℤ → Word 2}
    {D : ℕ → Time} {ε δ : ℕ → ℝ}
    {Ω : Type} [MeasurableSpace Ω] {k : ℕ} {t : Time}

/-- Once t is less than the top radius, the whole window
at that radius precedes 2D. -/
theorem before_twice {a u : Time} (reached : t < a) (near : nearDate a t u) :
    u < 2*a := by
  rw [two_mul]
  exact near.2.trans_lt (add_lt_add_left reached a)

/-- At the top level initial stability bounds the probability
of failure on the entire window. Starting at the wrong
configuration accounts for a null set only. -/
theorem top_estimate (I : StableInput A C ρ D ε δ)
    (η : RandomHistory Ω ℤ (Letters cap k)) (f : Filtration η.path)
    (ok : (A.M k).trajectories η f) (init : starts η (prepared A C ρ k))
    (z : ℤ) (reach : t < D k) :
    η.law.real (failure A C ρ D 0 k z t η.path) < ε k := by
  let _ : IsProbabilityMeasure η.law := η.prob
  let bad := {ω | atTime (η.path ω) 0 ≠ prepared A C ρ k}
  have zero : η.law.real bad = 0 := by
    rw [Measure.real,show η.law bad = 0 from ae_iff.mp init,ENNReal.toReal_zero]
  have sub : failure A C ρ D 0 k z t η.path ⊆
      bad ∪ changes η.path (place H k z) (2*D k) := by
    intro ω no
    by_contra missing
    have e : atTime (η.path ω) 0 = prepared A C ρ k :=
      by_contra fun ne => missing (Or.inl ne)
    apply no
    intro u hu
    have sam : η.path ω (place H k z) u = η.path ω (place H k z) 0 :=
      by_contra fun ne => missing (Or.inr ⟨u,before_twice reach hu,ne⟩)
    rw [sam,show η.path ω (place H k z) 0 = _ from congrFun e (place H k z)]
    exact prepared_value I.toCoded _ _
  refine (measureReal_mono sub).trans_lt ((measureReal_union_le _ _).trans_lt ?_)
  rw [zero,zero_add]
  exact I.stable k η f ok init _

/-- The difference-event estimate in 4.25 applies at the
physical address obtained by dividing the lattice index. -/
theorem loss_estimate (I : StableInput A C ρ D ε δ)
    (η : RandomHistory Ω ℤ (Letters cap k)) (f : Filtration η.path)
    (ok : (A.M k).trajectories η f) (init : starts η (prepared A C ρ k))
    (z : ℤ) (t : Time) :
    η.law.real (loss A C D k z t η.path) < δ k := by
  have inp : starts η ((A.Φ k).encode (prepared A C ρ (k+1))) := by
    rwa [I.encoded]
  have h := (I.trickle k).2.2.2.2 η f _ (I.valid (k+1)) ok inp
    (place H (k+1) (parent H k z)) (address H k z) t
  rw [amplifier_sizes I.unit I.trickle k,parent_seat] at h
  exact h

/-- Equation (5.10), starting at any level. The top
initial error and all intervening trickle-down costs
bound failure of the full intersection of window events. -/
theorem estimate510 (I : StableInput A C ρ D ε δ) (clear : specifiedInput ρ)
    (η : RandomHistory Ω ℤ (Letters cap k)) (f : Filtration η.path)
    (ok : (A.M k).trajectories η f) (init : starts η (prepared A C ρ k))
    (z : ℤ) (n : ℕ) (reach : t < D (k+n)) :
    η.law.real (failure A C ρ D n k z t η.path) <
      ε (k+n) + ∑ j ∈ Finset.range n, δ (k+j) := by
  induction n generalizing k z with
  | zero =>
    simpa only [Finset.range_zero,Finset.sum_empty,add_zero] using
      top_estimate I η f ok init z reach
  | succ n ih =>
    let _ : IsProbabilityMeasure η.law := η.prob
    have inp : starts η ((A.Φ k).encode (prepared A C ρ (k+1))) := by
      rwa [I.encoded]
    obtain ⟨ζ,g,rel,path,beg⟩ := (A.sim k).lift η f _ (I.valid (k+1)) ok inp
    have higher := ih ζ g path beg (parent H k z)
      (by rw [Nat.succ_add]; exact reach)
    have eq : ζ.path = (A.Φ k).project ∘ η.path := funext rel.history
    rw [rel.same_law,eq] at higher
    have lower := loss_estimate I η f ok init z t
    have bound := (measureReal_mono (failure_step I clear n k z t η.path)).trans_lt
      ((measureReal_union_le _ _).trans_lt (add_lt_add higher lower))
    rw [Finset.sum_range_succ',← add_assoc]
    simpa only [Nat.succ_add,Nat.add_succ,Nat.add_zero] using bound

end
end Gacs.Paper
