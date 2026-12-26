module

public import Gacs.Paper.Lift21.ScoreTarget

/-! §21.11, the weakest form the probability bound can use. A plan of
requests is good for a target when every history without an arrival has
few rounds in which all of its readings came out well. Nothing is said
about sizes, about a visited germ, or about what is left at a due date. -/

@[expose] public section

namespace Gacs.Paper.Lift21
open MeasureTheory Eleven SelfOrg Nineteen
open scoped Classical ENNReal
noncomputable section
variable {b : Bottom} {c : ℝ} (m : Trial b c) (u : Orbit b) (n : ℕ) (x : ℤ)

/-- The rounds in which no reading that was asked for came out badly. -/
def unspoiled {N : ℕ} {H : Set (Sample b)} (p : Schedule b n (zone b.plan n x) N H)
    (w : Sample b) : Finset (Fin N) :=
  Finset.univ.filter fun i => ¬adverseAt n m u x p w i

def Counted : Prop :=
  ∃ p : Plan m u n x, ∀ w ∈ pending m u n x,
    (unspoiled m u n x p w).card ≤ allowance b.plan n c

def fewGood (D : Draws b (zone b.plan n x) (rounds b.plan n)) : Set (Sample b) :=
  {w | ∃ s : Finset (Fin (rounds b.plan n)), s.card ≤ allowance b.plan n c ∧
    ∀ i, i ∉ s → ∃ j, w ∈ faults m u n D i j}

theorem fewGood_cost (hc : 1 < c) (h : speed * rate c b.plan ≤ (b.plan.a:ℝ)^2)
    (hf : Ready b.plan) (f : Funded u m) (d : Sources u m)
    (D : Draws b (zone b.plan n x) (rounds b.plan n)) (ap : Apart n D) :
    paid m (zone b.plan n x) (fewGood m u n x D) (portion b.plan n c) :=
  reduce (p := 2^(allowance b.plan n c) * (63/64)^(rounds b.plan n))
    (Seven.pointwise m.μ (coins m u n D hf f d ap (allowance b.plan n c)))
    (Set.Subset.refl _) (Filter.Eventually.of_forall fun _ a => a) (rounds_cost _ _ _ hc h)

/-- The scored chase is one way to obtain the count. -/
theorem counted_of_scored (hc : 1 < c) {F : Fields u n} {p : Plan m u n x}
    (a : ScoredPursuit m u n x F (pending m u n x) p) : Counted m u n x := by
  refine ⟨p,fun w o => ?_⟩
  let N := rounds b.plan n
  let T (i : Fin (N+1)) := {z : Visit // a.tag w i.val z ∧ z.date ≤ openAt b.plan n i.val}
  obtain ⟨z,v,h⟩ := a.initial w o (seeded m u n x o.1)
  let first : T 0 := ⟨z,v,h⟩
  have step (i : Fin N) (q : T i.castSucc) :
      ∃ y : T i.succ, scoredStep m u n x F w a.score p i q.val y.val := by
    obtain ⟨r,d⟩ := fits_time u n F w (i := i) q.property.2
    obtain ⟨z',tag,_,k⟩ := a.forward w o i q.val q.property.1 d
    exact ⟨⟨z',tag,k.1.trans r⟩,k⟩
  choose next ok using step
  let path := Fin.induction (motive := T) first next
  let L (i : Fin (N+1)) := a.score w i.val (path i).val
  have moves (i : Fin N) :
      scoredStep m u n x F w a.score p i (path i.castSucc).val (path i.succ).val := by
    unfold path
    rw [Fin.induction_succ]
    exact ok i _
  refine le_trans (Finset.card_le_card ?_) (priced L b.plan n c hc
    (fun i => a.pos w o _ _ (path i).property.1) (fun i => (moves i).2.1)
    (a.cap w o _ _ (path (Fin.last N)).property.1))
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,
    (moves i).2.2.resolve_right (Finset.mem_filter.mp hi).2⟩

structure CountedDevelopment : Prop where
  pursue : ∀ k y, Counted m u k y
  advance : ∀ k y w, LocalInput m u k y w → arrived u w k y → oneBody u w k y
  origins : ∀ k y w, LocalInput m u k y w → arrived u w k y → Attributed m u w k y

def CountTrails :=
  ∀ k y, ∃ D : Draws b (zone b.plan k y) (rounds b.plan k),
    Apart k D ∧ ∀ w, LocalInput m u k y w →
      controlled m (shown u) k w y ∨ w ∈ fewGood m u k y D

theorem countTrails (a : Margins c b.plan) (l : LocalTransport u m)
    (g : CountedDevelopment m u) : CountTrails m u := by
  intro k y
  obtain ⟨p,few⟩ := g.pursue k y
  refine ⟨p.draws,p.apart_draws,?_⟩
  intro w e
  by_cases v : arrived u w k y
  · exact Or.inl (completed m u k y a e v l (g.advance k y w e v) (g.origins k y w e v))
  · refine Or.inr ⟨_,few w ⟨e,v⟩,fun i hi => ?_⟩
    have bad : adverseAt k m u y p w i := by
      by_contra no
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i,no⟩)
    exact paid_read k m u y p ⟨e,v⟩ e bad

theorem countTransfer (hc : 1 < c) (hf : Ready b.plan)
    (h : speed * rate c b.plan ≤ (b.plan.a:ℝ)^2) (f : Funded u m)
    (src : Sources u m) (d : CountTrails m u) :
    TransferCost m (shown u) := by
  intro k y
  let t := anchor b.plan k y
  choose D ap r using d k
  let E (i : ℕ) := fewGood m u k (t i) (D (t i))
  have a (i) (l : i ∈ targets) :
      paid m (band b.plan (k+1) y) (E i) (portion b.plan k c) := by
    refine reduce (fewGood_cost m u k (t i) hc h hf f src (D (t i)) (ap (t i))) ?_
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

def CountedTargetGoal : Prop :=
  (∀ d : ℝ, 1 < d →
    ∃ g : Bottom, Margins d g.plan ∧ ∃ u : Nineteen.Scheme g,
      ∃ s : Twenty.Hardware u, Twenty.Uniform u s ∧
        ∀ t : Trial g d, Twenty.Physical u s t ∧ LocalTransport (Nineteen.scheme u) t ∧
          CountedDevelopment t (Nineteen.scheme u)) →
    SelfOrg.WideTarget

theorem countedTarget : CountedTargetGoal := by
  intro mass
  apply target_of_implementation
  intro d hd
  obtain ⟨g,a,q,v,k,r⟩ := mass d hd
  have l (t : Trial g d) := (r t).2.1
  have z (t : Trial g d) := Twenty.copies_present q v t (r t).1
  refine ⟨g,a.ready,scheme q,fun t => Twenty.clean q v t k (r t).1,fun t => (z t).1,l,
    fun t => (z t).2,?_⟩
  exact fun t paidFor => countTransfer t (scheme q) hd a.ready a.enough
    paidFor (copies_pay (scheme q) t (z t).1) (countTrails t (scheme q) a (l t) (r t).2.2)

end
end Gacs.Paper.Lift21
#print axioms Gacs.Paper.Lift21.countedTarget
#print axioms Gacs.Paper.Lift21.counted_of_scored
