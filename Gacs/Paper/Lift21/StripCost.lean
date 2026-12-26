module

public import Gacs.Paper.Lift21.Cover
public import Gacs.Paper.Lift21.Charges

/-! C → B via E. Close all the 21.14 probability obligations from the actual growth alternatives on individual two-body targets. -/

@[expose] public section

namespace Gacs.Paper.Lift21

open MeasureTheory Eleven SelfOrg
open scoped Classical ENNReal
noncomputable section

variable {b : Bottom} {c : ℝ} (m : Trial b c) (u : Orbit b) (n : ℕ) (a x : ℤ)
    {V : Seven.Region} {N : ℕ} (d : Draws b V N)

/-- The pathwise outcome of repeating 21.10. A shortfall in the
growth ratio has a witness among that attempt's stopped choices. -/
def series (w : Sample b) :=
  ∃ L : Fin (N+1) → ℕ, (∀ i, 0 < L i) ∧
    (∀ i : Fin N, L i.castSucc ≤ L i.succ) ∧ L (Fin.last N) ≤ 5*Q b.plan.R n ∧
    ∀ i, grows L i ∨ ∃ j, w ∈ faults m u n d i j

/-- The 21.11 probability conclusion applies to the given physical
orbit with guarded coin payments, including adaptive contests. -/
theorem series_cost (hc : 1 < c) (h : speed * rate c b.plan ≤ (b.plan.a:ℝ)^2)
    (hf : Ready b.plan) (f : Funded u m) (d : Sources u m)
    (D : Draws b V (rounds b.plan n)) (ap : Apart n D) :
    paid m V {w | series m u n D w} (portion b.plan n c) := by
  refine reduce (p := 2^(allowance b.plan n c) * (63/64)^(rounds b.plan n))
    (Seven.pointwise m.μ (coins m u n D hf f d ap (allowance b.plan n c)))
    (Set.Subset.refl _) (Filter.Eventually.of_forall ?_) (rounds_cost _ _ _ hc h)
  rintro w ⟨L,p,v,z,e⟩
  refine ⟨gains L, few L _ _ _ hc p v z,?_⟩
  intro i hi
  exact (e i).resolve_left fun g =>
    hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i,g⟩)

/-- The precise 21.12 input on K', with the actual history outside
the small hole. The damage test includes the 10.16 padding. -/
structure LocalInput (w : Sample b) : Prop where
  init : w ∈ SelfOrg.starts m
  level : reliable u m n w
  next : reliable u m (n+1) w
  clean : ∀ y, left b.plan n x ≤ y → y < right b.plan n x → ∀ t : Time,
    t ≤ endDate b.plan n →
    (endDate b.plan n:Time) < t + Ysize b.plan n*(upper b.plan.R n:Time) →
      Ten.point y t ∉ scars b n w
  initial : ∃ lo hi : ℤ, lo ≤ hi ∧ hi-lo ≤ 7*span b.plan n ∧ 3*(hi-lo) < B b.plan.R (n+1) ∧
    ∀ y, left b.plan n x ≤ y → y+(B b.plan.R n:ℤ) ≤ right b.plan n x →
      (y+(B b.plan.R n:ℤ) ≤ lo ∨ hi ≤ y) →
        germBlue (shown u) w m.msg n (start b.plan n) y

/-- The support and one-hole hypotheses for every target follow
from the same two exceptions F₁ and F₂, without paying twice. -/
theorem local_input (hf : Ready b.plan) (f : Funded u m)
    {w : Sample b} (h : w ∈ residual m (shown u) n a) {i : ℕ} (r : i ∈ targets) :
    LocalInput m u n (anchor b.plan n a i) w := by
  obtain ⟨v,g,⟨lo,hi,z,tiny,size,e⟩,_⟩ := h
  have inK := interior b.plan n a hf r
  refine ⟨v,f.history w v n,f.history w v (n+1),?_,lo,hi,z,tiny,size,?_⟩
  · intro y l u
    exact g y (inK.1.trans l) ((u.trans_le inK.2).trans_eq (extent b.plan n a).symm)
  · intro y l u
    exact e y (inK.1.trans l) (u.trans inK.2)


def zone (f : Layout) (k : ℕ) (y : ℤ) : Seven.Region :=
  {z | left f k y ≤ z.1 ∧ z.1 < right f k y}

/-- An explicit deterministic interface to 21.10–12. The stopped
policy for a target must be defined before the history is specified. -/
def Trails :=
  ∀ k y, ∃ D : Draws b (zone b.plan k y) (rounds b.plan k),
    Apart k D ∧ ∀ w, LocalInput m u k y w →
      controlled m (shown u) k w y ∨ series m u k D w

/-- Charge the whole residual of 21.14, combining all translates.
All stochastic reasoning comes from the started PCA and its reserves. -/
theorem transfer (hc : 1 < c) (hf : Ready b.plan)
    (h : speed * rate c b.plan ≤ (b.plan.a:ℝ)^2) (f : Funded u m)
    (src : Sources u m) (d : Trails m u) :
    TransferCost m (shown u) := by
  intro k y
  let t := anchor b.plan k y
  choose D ap r using d k
  let E (i : ℕ) := {w | series m u k (D (t i)) w}
  have a (i) (l : i ∈ targets) :
      paid m (band b.plan (k+1) y) (E i) (portion b.plan k c) := by
    refine reduce (series_cost m u k hc h hf f src (D (t i)) (ap (t i))) ?_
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
