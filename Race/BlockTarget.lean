module

public import Race.Blocks
public import Race.Counted

/-! §21.11-14 from growth in separate blocks. This is the weakest form of growth the probability bound
can use: a legal plan of requests, cut into rounds and blocks, such that a clean history without an
arrival spoils every block. The shape of a block is free as long as its price, taken to the number of
blocks, is within the share of the level. -/

@[expose] public section

namespace Gacs.Paper.Lift21
open MeasureTheory Eleven SelfOrg Nineteen
open scoped Classical ENNReal
noncomputable section
variable {b : Bottom} {c : ℝ} (m : Trial b c) (u : Orbit b) (n : ℕ) (x : ℤ)

/-- A block: its rounds, the coins of each round, and the sets of rounds that ruin it. -/
structure Shape where
  rounds : ℕ
  coins : Fin rounds → ℕ
  ruin : Finset (Finset (Fin rounds))

def Shape.price (s : Shape) : ℝ≥0∞ :=
  Many.blockPrice s.ruin fun r => ENNReal.ofReal (Many.roundPrice (s.coins r))

abbrev BlockPlan (s : Shape) (N : ℕ) :=
  Many.Schedule b n (zone b.plan n x) (fun i : Fin N × Fin s.rounds => s.coins i.2) (pending m u n x)

/-- The coins of the shape are nearly fair at every height. -/
def Shape.fits (s : Shape) (m : Trial b c) : Prop :=
  ∃ e, (∀ r, Fair (s.coins r) e) ∧ ∀ k, bias b.plan.R m.η k ≤ e

def Blocked : Prop :=
  ∃ (s : Shape) (N : ℕ), s.fits m ∧ s.price ^ N ≤ ENNReal.ofReal (portion b.plan n c) ∧
    ∃ p : BlockPlan m u n x s N, ∀ w ∈ pending m u n x, ∀ k, Many.failed m u n x p s.ruin w k

/-- The chance that a clean history does not arrive is within the share of the level. -/
theorem blocked_cost (f : Funded u m) (d : Sources u m) (g : Blocked m u n x) :
    ∃ E, paid m (zone b.plan n x) E (portion b.plan n c) ∧
      ∀ w, LocalInput m u n x w → ¬arrived u w n x → w ∈ E := by
  obtain ⟨s,N,⟨e,fair,low⟩,price,p,all⟩ := g
  obtain ⟨E,cost,mem⟩ := Many.failed_cost m u n x s.ruin fair low f d p
  rw [Fintype.card_fin] at cost
  refine ⟨E,Seven.insured_mono (Seven.pointwise m.μ cost) (Set.Subset.refl _)
    (Filter.Eventually.of_forall fun _ a => a) price,fun w l no => ?_⟩
  exact mem w ⟨l,no⟩ l (all w ⟨l,no⟩)

structure BlockedDevelopment : Prop where
  pursue : ∀ k y, Blocked m u k y
  advance : ∀ k y w, LocalInput m u k y w → arrived u w k y → oneBody u w k y
  origins : ∀ k y w, LocalInput m u k y w → arrived u w k y → Attributed m u w k y

def PaidTrails :=
  ∀ k y, ∃ E, paid m (zone b.plan k y) E (portion b.plan k c) ∧
    ∀ w, LocalInput m u k y w → controlled m (shown u) k w y ∨ w ∈ E

theorem paidTrails (a : Margins c b.plan) (l : LocalTransport u m) (f : Funded u m) (d : Sources u m)
    (g : BlockedDevelopment m u) : PaidTrails m u := by
  intro k y
  obtain ⟨E,cost,mem⟩ := blocked_cost m u k y f d (g.pursue k y)
  refine ⟨E,cost,fun w e => ?_⟩
  by_cases v : arrived u w k y
  · exact Or.inl (completed m u k y a e v l (g.advance k y w e v) (g.origins k y w e v))
  · exact Or.inr (mem w e v)

theorem paidTransfer (hf : Ready b.plan) (f : Funded u m) (d : PaidTrails m u) :
    TransferCost m (shown u) := by
  intro k y
  let t := anchor b.plan k y
  choose D ap r using d k
  let E (i : ℕ) := D (t i)
  have a (i) (l : i ∈ targets) :
      paid m (band b.plan (k+1) y) (E i) (portion b.plan k c) := by
    refine reduce (ap (t i)) ?_ (Filter.Eventually.of_forall fun _ e => e) le_rfl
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

def BlockedTargetGoal : Prop :=
  (∀ d : ℝ, 1 < d →
    ∃ g : Bottom, Margins d g.plan ∧ ∃ u : Nineteen.Scheme g,
      ∃ s : Twenty.Hardware u, Twenty.Uniform u s ∧
        ∀ t : Trial g d, Twenty.Physical u s t ∧ LocalTransport (Nineteen.scheme u) t ∧
          BlockedDevelopment t (Nineteen.scheme u)) →
    SelfOrg.WideTarget

theorem blockedTarget : BlockedTargetGoal := by
  intro mass
  apply target_of_implementation
  intro d hd
  obtain ⟨g,a,q,v,k,r⟩ := mass d hd
  have l (t : Trial g d) := (r t).2.1
  have z (t : Trial g d) := Twenty.copies_present q v t (r t).1
  refine ⟨g,a.ready,scheme q,fun t => Twenty.clean q v t k (r t).1,fun t => (z t).1,l,
    fun t => (z t).2,?_⟩
  exact fun t paidFor => paidTransfer t (scheme q) a.ready paidFor
    (paidTrails t (scheme q) a (l t) paidFor (copies_pay (scheme q) t (z t).1) (r t).2.2)

end
end Gacs.Paper.Lift21
#print axioms Gacs.Paper.Lift21.blockedTarget
