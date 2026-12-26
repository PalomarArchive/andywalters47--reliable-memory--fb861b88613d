module

public import Gacs.Paper.Lift21.ScoreTarget
public import RingNoise

/-! (21.19)-(21.24) for any path law ν that starts correctly almost surely.
`m` supplies the message, the noise bounds and every path-by-path fact. Its own
law is never used. The price certificates are the ones of the line. -/

@[expose] public section

namespace Gacs.Paper.RingStrips

open MeasureTheory Eleven SelfOrg Lift21
open scoped Classical ENNReal
noncomputable section

variable {b : Bottom} {c : ℝ} (m : Trial b c) (ν : Measure (Sample b))
    {V W R : Seven.Region} {E F : Set (Sample b)} {p q : ℝ}

def spent (V : Seven.Region) (E : Set (Sample b)) (p : ℝ) :=
  Seven.insured m.matrix ν V E (ENNReal.ofReal p)

variable {m ν}

theorem reduce (h : spent m ν V E p) (a : V ⊆ W) (e : ∀ᵐ w ∂ν, w ∈ F → w ∈ E) (d : p ≤ q) :
    spent m ν W F q := Seven.insured_mono h a e (ENNReal.ofReal_le_ofReal d)

theorem add (a : spent m ν V E p) (d : spent m ν V F q) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    spent m ν V (E ∪ F) (p+q) := by
  obtain ⟨A,_,pa,ea⟩ := Seven.cover_ae a
  obtain ⟨B,_,pb,eb⟩ := Seven.cover_ae d
  unfold spent
  rw [ENNReal.ofReal_add hp hq]
  refine Seven.insured_mono (Seven.pointwise ν (Seven.either pa pb))
    (Set.union_subset (Set.Subset.refl _) (Set.Subset.refl _)) ?_ le_rfl
  filter_upwards [ea,eb] with w ha hb
  exact fun i => Or.imp ha hb i

theorem pair (a : spent m ν V E p) (d : spent m ν W F p) (hp : 0 ≤ p)
    (dis : Disjoint V W) (l : V ⊆ R) (r : W ⊆ R) : spent m ν R (E ∩ F) (p^2) := by
  obtain ⟨A,_,pa,ea⟩ := Seven.cover_ae a
  obtain ⟨B,_,pb,eb⟩ := Seven.cover_ae d
  unfold spent
  rw [ENNReal.ofReal_pow hp,sq]
  refine Seven.insured_mono (Seven.pointwise ν (Seven.both pa pb dis))
    (Set.union_subset l r) ?_ le_rfl
  filter_upwards [ea,eb] with w ha hb
  exact fun i => ⟨ha i.1,hb i.2⟩

theorem count {ι : Type} {I : Finset ι} {A : ι → Set (Sample b)}
    (a : ∀ i ∈ I, spent m ν V (A i) p) : spent m ν V {w | ∃ i ∈ I, w ∈ A i} (I.card * p) := by
  unfold spent
  rw [← nsmul_eq_mul, ENNReal.ofReal_nsmul, ← Finset.sum_const]
  exact Seven.insured_sum (A := A) a

variable (m ν)

theorem box_spent (n : ℕ) (V : Seven.Region) (l : ℤ) (t x y : ℕ)
    (room : ∀ i : ℕ × ℕ, i.1 < x → Seven.region (Ten.window
      (Eleven.size b.plan.large n) (tile b.plan n l t i)) ⊆ V) :
    spent m ν V (rectangle b n l t x y) ((↑(x*y:ℕ):ℝ) * error b.plan.R m.η n) := by
  let grid := Finset.range x ×ˢ Finset.range y
  let E (i : ℕ × ℕ) := Ten.hits (Eleven.size b.plan.large n) (scars b n) (tile b.plan n l t i)
  have h := m.restoration n
  have each (i : ℕ × ℕ) (k : i ∈ grid) : spent m ν V (E i) (error b.plan.R m.η n) := by
    simp only [grid,Finset.mem_product,Finset.mem_range] at k
    exact Seven.pointwise ν (Seven.monotone (h (tile b.plan n l t i))
      (room i k.1) (Set.Subset.refl _) le_rfl)
  apply reduce (count each) (Set.Subset.refl _)
  · apply Filter.Eventually.of_forall
    intro w d
    simp only [rectangle,Set.mem_iUnion,Set.mem_ofPred_eq,grid,E,exists_prop] at d ⊢
    exact d
  · simp [grid]

theorem damage_spent (n : ℕ) (a : ℤ) :
    spent m ν (band b.plan (n+1) a) (damage n a b) (SelfOrg.loss b.plan m.η n) := by
  have v := sizes b.plan n
  refine reduce (box_spent m ν n _ (roomL b.plan n a) (endDate b.plan n)
    (X b.plan n) (Ysize b.plan n) (housed _ _ _)) (Set.Subset.refl _)
    (Filter.Eventually.of_forall (fun _ h => h)) ?_
  rw [SelfOrg.loss]
  apply mul_le_mul_of_nonneg_right _ (positive b.plan.large m.pos n).1.le
  exact funded_box b.plan n ((Nat.sub_le _ _).trans v.2.2.2.2.2.1) (padded_size b.plan n)

variable (u : Image b)

/-- One strip of level j fails at the price σ, charged to its own band. -/
def fundedOn (j : ℕ) := ∀ z, spent m ν (band b.plan j z) (poor m u j z) (σ c b.plan j)

theorem pairs_spent (n : ℕ) (a : ℤ) (h : fundedOn m ν u n) :
    spent m ν (band b.plan (n+1) a) (pairEvent n a m u) (pairPrice c b.plan n) := by
  let E (z : ℤ × ℤ) := poor m u n z.1 ∩ poor m u n z.2
  have each (z) (l : z ∈ pairs b.plan n a) :
      spent m ν (band b.plan (n+1) a) (E z) (σ c b.plan n ^ 2) := by
    obtain ⟨k,d⟩ := Finset.mem_filter.mp l
    obtain ⟨i,j⟩ := Finset.mem_product.mp k
    exact pair (h _) (h _) (by unfold σ Adaptive.sigma; positivity) (separate _ _ _ _ d)
      (inside _ _ _ _ i) (inside _ _ _ _ j)
  refine reduce (count each) (Set.Subset.refl _)
    (Filter.Eventually.of_forall (fun _ e => e)) ?_
  rw [pairPrice,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast pair_count b.plan n a

variable (good : ∀ᵐ w ∂ν, w ∈ SelfOrg.starts m)
include good

theorem first_spent : fundedOn m ν u 0 := by
  intro z
  refine Seven.insured_mono (Seven.pointwise ν
    (Seven.impossible m.matrix (band b.plan 0 z) 0)) (Set.Subset.refl _) ?_ zero_le
  filter_upwards [good] with w e
  intro fail
  apply False.elim
  apply fail
  simpa only [start,rise,Finset.range_zero,Finset.sum_empty,mul_zero,Nat.cast_zero]
    using initial_blue u e z

theorem step_spent (n : ℕ) (hc : 1 < c) (hf : Ready b.plan) (h : fundedOn m ν u n)
    (lift : ∀ z, spent m ν (band b.plan (n+1) z) (residual m u n z) (θ c b.plan n)) :
    fundedOn m ν u (n+1) := by
  intro x
  have d : 0 ≤ SelfOrg.loss b.plan m.η n :=
    mul_nonneg (zero_le_one.trans (funded_read b.plan n))
      (positive b.plan.large m.pos n).1.le
  have p : 0 ≤ pairPrice c b.plan n := sq_nonneg _
  have t : 0 ≤ θ c b.plan n := (Real.exp_pos _).le
  have total := add (add (damage_spent m ν n x) (pairs_spent m ν u n x h) d p)
    (lift x) (add_nonneg d p) t
  refine reduce total (Set.Subset.refl _) ?_ (recursion c b.plan n hc hf m.pos m.small)
  exact good.mono fun w g => split m u n x hf g

omit good

/-- The growth charge. Every random step is still a priced coin of the line. -/
theorem growth_spent (o : Orbit b) (hc : 1 < c) (hf : Ready b.plan)
    (h : speed * rate c b.plan ≤ (b.plan.a:ℝ)^2) (f : Funded o m)
    (src : Sources o m) (d : ScoreTrails m o) (k : ℕ) (y : ℤ) :
    spent m ν (band b.plan (k+1) y) (residual m (shown o) k y) (θ c b.plan k) := by
  let t := Lift21.anchor b.plan k y
  choose D ap r using d k
  let E (i : ℕ) := {w | ScoreSeries m o k (t i) w (D (t i))}
  have a (i) (l : i ∈ targets) :
      spent m ν (band b.plan (k+1) y) (E i) (portion b.plan k c) := by
    refine reduce (p := 2^(allowance b.plan k c) * (63/64)^(rounds b.plan k))
      (Seven.pointwise ν (coins m o k (D (t i)) hf f src (ap (t i)) (allowance b.plan k c))) ?_
      (Filter.Eventually.of_forall ?_) (rounds_cost _ _ _ hc h)
    · have p := interior b.plan k y hf l
      have s : 0 ≤ span b.plan k := by unfold span; positivity
      intro z g
      have l := p.1.trans g.1
      have q := g.2.trans_le p.2
      unfold roomL at l
      unfold roomR at q
      exact ⟨le_trans (le_add_of_nonneg_right s) l, q.trans_le (sub_le_self _ s)⟩
    · rintro w ⟨L,p,v,z,e⟩
      refine ⟨gains L, priced L _ _ _ hc p v z,?_⟩
      intro i hi
      exact (e i).resolve_left fun g => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i,g⟩)
  refine reduce (count a) (Set.Subset.refl _) (Filter.Eventually.of_forall ?_) (translates _ _ _)
  intro w miss
  by_contra v
  apply miss.2.2.2
  apply Lift21.cover
  intro i hi
  exact (r (t i) w (local_input m o k y hf f miss hi)).resolve_right fun g => v ⟨i,hi,g⟩

/-- Every strip of every level has its own reserve under ν. -/
theorem all_spent (o : Orbit b) (hc : 1 < c) (hf : Ready b.plan)
    (h : speed * rate c b.plan ≤ (b.plan.a:ℝ)^2) (f : Funded o m)
    (src : Sources o m) (d : ScoreTrails m o) (good : ∀ᵐ w ∂ν, w ∈ SelfOrg.starts m) (j : ℕ) :
    fundedOn m ν (shown o) j := by
  induction j with
  | zero => exact first_spent m ν _ good
  | succ i ih => exact step_spent m ν _ good i hc hf ih (growth_spent m ν o hc hf h f src d i)

end
end Gacs.Paper.RingStrips
#print axioms Gacs.Paper.RingStrips.all_spent
