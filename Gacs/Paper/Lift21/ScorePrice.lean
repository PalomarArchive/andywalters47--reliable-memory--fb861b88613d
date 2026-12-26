module

public import Gacs.Paper.Lift21.ScoredBridge

/-! A gain uses all the physical constraints of a visit. Only the proof rank differs. No extra stopped choice is charged. -/

@[expose] public section

namespace Gacs.Paper.Lift21
open MeasureTheory Eleven SelfOrg
open scoped Classical ENNReal
noncomputable section
variable {b : Bottom} {c : ℝ} (m : Trial b c) (u : Orbit b) (n : ℕ) (x : ℤ)
theorem score_cost (hc : 1 < c) (h : speed * rate c b.plan ≤ (b.plan.a:ℝ)^2)
    (hf : Ready b.plan) (f : Funded u m) (d : Sources u m)
    (x : ℤ) (D : Draws b (zone b.plan n x) (rounds b.plan n)) (ap : Apart n D) :
    paid m (zone b.plan n x) {w | ScoreSeries m u n x w D} (portion b.plan n c) := by
  refine reduce (p := 2^(allowance b.plan n c) * (63/64)^(rounds b.plan n))
    (Seven.pointwise m.μ (coins m u n D hf f d ap (allowance b.plan n c)))
    (Set.Subset.refl _) (Filter.Eventually.of_forall ?_) (rounds_cost _ _ _ hc h)
  rintro w ⟨L,p,v,z,e⟩
  refine ⟨gains L, priced L _ _ _ hc p v z,?_⟩
  intro i hi
  exact (e i).resolve_left fun g =>
    hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i,g⟩)

def ScoreTrails :=
  ∀ k y, ∃ D : Draws b (zone b.plan k y) (rounds b.plan k),
    Apart k D ∧ ∀ w, LocalInput m u k y w →
      controlled m (shown u) k w y ∨ ScoreSeries m u k y w D

/-- Charge the whole residual of 21.14, combining all translates.
All stochastic reasoning comes from the started PCA and its reserves. -/
theorem scoreTransfer (hc : 1 < c) (hf : Ready b.plan)
    (h : speed * rate c b.plan ≤ (b.plan.a:ℝ)^2) (f : Funded u m)
    (src : Sources u m) (d : ScoreTrails m u) :
    TransferCost m (shown u) := by
  intro k y
  let t := anchor b.plan k y
  choose D ap r using d k
  let E (i : ℕ) := {w | ScoreSeries m u k (t i) w (D (t i))}
  have a (i) (l : i ∈ targets) :
      paid m (band b.plan (k+1) y) (E i) (portion b.plan k c) := by
    refine reduce (score_cost m u k hc h hf f src (t i) (D (t i)) (ap (t i))) ?_
      (Filter.Eventually.of_forall fun _ e => e) le_rfl
    have p := interior b.plan k y hf l
    have s : 0 ≤ span b.plan k := by unfold span; positivity
    intro z g
    have l := p.1.trans g.1
    have q := g.2.trans_le p.2
    unfold roomL at l
    unfold roomR at q
    exact ⟨le_trans (le_add_of_nonneg_right s) l, q.trans_le (sub_le_self _ s)⟩
  refine reduce (count a) (Set.Subset.refl _) (Filter.Eventually.of_forall ?_)
    (translates _ _ _)
  intro w miss
  by_contra v
  apply miss.2.2.2
  apply cover
  intro i hi
  exact (r (t i) w (local_input m u k y hf f miss hi)).resolve_right
    fun g => v ⟨i,hi,g⟩

end
end Gacs.Paper.Lift21

