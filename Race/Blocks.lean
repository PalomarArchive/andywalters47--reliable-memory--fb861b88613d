module

public import Race.Many

/-! §21.11, growth in separate blocks. The rounds of a level are cut into blocks. In a block there are
sets of rounds, and the block fails when in one of these sets every round was spoiled by one of its own
coins. Different blocks and different rounds use separate windows, so the price that all blocks fail is
the price of one to the power of their number. Nothing is asked to survive from block to block. -/

@[expose] public section

namespace Gacs.Paper.Lift21.Many
open MeasureTheory Eleven SelfOrg
open scoped Classical ENNReal
noncomputable section
open Seven (Process Paths Region Budget allocated covers)

section
variable {q : ℕ} {P : Seven.Wide.Noise q} {V : Region} {β ρ : Type} [Fintype β]

/-- The price of one block with these sets of rounds. -/
def blockPrice (F : Finset (Finset ρ)) (p : ρ → ℝ≥0∞) : ℝ≥0∞ := ∑ S ∈ F, ∏ r ∈ S, p r

theorem sum_budget {κ : Type} (F : Finset κ) {B : κ → Process q} {p : κ → ℝ≥0∞} {R : Paths q → Region}
    (b : ∀ k ∈ F, Budget P V (p k) (B k)) (a : ∀ k ∈ F, allocated (B k) R) :
    Budget P V (∑ k ∈ F, p k) (fun n w => ∑ k ∈ F, B k n w) ∧
      allocated (fun n w => ∑ k ∈ F, B k n w) R := by
  constructor
  · induction F using Finset.induction_on with
    | empty => simpa using Seven.constant_budget P V 0
    | @insert i F hi ih =>
      simp only [Finset.sum_insert hi]
      have v := Seven.combine (b i (Finset.mem_insert_self _ _))
        (ih (fun k h => b k (Finset.mem_insert_of_mem h)) (fun k h => a k (Finset.mem_insert_of_mem h)))
      rwa [Set.union_self] at v
  · intro n w x y e
    exact Finset.sum_congr rfl fun k h => a k h n w x y e

/-- All blocks fail: the price is the product. The rounds are only required to be priced one by one
and to spend in separate places on every path. -/
theorem blocks_cost [Finite ρ] (F : Finset (Finset ρ)) {bad : β → ρ → Set (Paths q)}
    {R : β → ρ → Paths q → Region} {p : ρ → ℝ≥0∞}
    (f : ∀ b r, ∃ D, Budget P V (p r) D ∧ allocated D (R b r) ∧
      ∃ t : ℕ, ∀ k ≥ t, ∀ w ∈ bad b r, 1 ≤ D k w)
    (sep : ∀ w b r b' r', (b,r) ≠ (b',r') → Disjoint (R b r w) (R b' r' w)) :
    covers P V {w | ∀ b, ∃ S ∈ F, ∀ r ∈ S, w ∈ bad b r} (blockPrice F p ^ Fintype.card β) := by
  have := Fintype.ofFinite ρ
  choose D a r t pay using f
  -- one set of rounds
  have set (b : β) (S : Finset ρ) := Seven.allocated_product (s := S) (R := R b) (f := D b) (p := p)
    (fun i _ => a b i) (fun i _ => r b i)
    (fun w i _ k _ ne => sep w b i b k (by simpa using ne))
  let W (b : β) (w : Paths q) : Region := Seven.over Finset.univ (fun i => R b i w)
  have wide (b : β) (S : Finset ρ) : allocated (fun n w => ∏ i ∈ S, D b i n w) (W b) := by
    intro n w x y e
    refine (set b S).2 n w x y fun z hz => e z ?_
    obtain ⟨i,_,l⟩ := hz
    exact ⟨i,Finset.mem_univ i,l⟩
  -- one block
  have block (b : β) := sum_budget F (fun S _ => (set b S).1) (fun S _ => wide b S)
  -- all blocks
  have all := (Seven.allocated_product (s := Finset.univ) (R := W)
    (f := fun b n w => ∑ S ∈ F, ∏ i ∈ S, D b i n w) (p := fun _ => blockPrice F p)
    (fun b _ => (block b).1) (fun b _ => (block b).2) (by
      intro w b _ b' _ ne
      apply Set.disjoint_left.mpr
      rintro z ⟨i,_,l⟩ ⟨i',_,l'⟩
      exact Set.disjoint_left.mp (sep w b i b' i' (by simp [ne])) l l')).1
  rw [Finset.prod_const,Finset.card_univ] at all
  refine ⟨_,all,Finset.univ.sup fun b => Finset.univ.sup (t b),fun k hk w hw => ?_⟩
  refine Finset.one_le_prod fun b _ => ?_
  obtain ⟨S,hS,h⟩ := hw b
  refine le_trans ?_ (Finset.single_le_sum (f := fun S => ∏ i ∈ S, D b i k w) (fun _ _ => zero_le) hS)
  refine Finset.one_le_prod fun i hi => pay b i k ?_ w (h i hi)
  exact ((Finset.le_sup (f := t b) (Finset.mem_univ i)).trans
    (Finset.le_sup (f := fun b => Finset.univ.sup (t b)) (Finset.mem_univ b))).trans hk
end

/-! One round. -/
section
variable {b : Bottom} {c : ℝ} (m : Trial b c) (u : Orbit b) (n : ℕ) {V : Seven.Region}

/-- The price of a round with M coins of bias e: one minus a fixed positive chance. -/
def roundPrice (M : ℕ) : ℝ := 1 - (7/16)^M/2

theorem roundPrice_lt (M : ℕ) : roundPrice M < 1 := by
  unfold roundPrice; have : (0:ℝ) < (7/16)^M := by positivity
  linarith

theorem roundPrice_pos (M : ℕ) : 0 < roundPrice M := by
  unfold roundPrice; have : (7/16:ℝ)^M ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

theorem round_cost {M : ℕ} {e : ℝ} (fair : Fair M e) (h : ∀ k, bias b.plan.R m.η k ≤ e)
    (p : Funded u m) (d : Sources u m) {J : Fin M → Seven.Interval} (s : ∀ j, Pick b (J j))
    (fits : ∀ j w, whereSpent (s j) w ⊆ V)
    (sep : ∀ w i j, i ≠ j → Disjoint (primary n (s i) w) (primary n (s j) w)) :
    ∃ D, Budget m.matrix V (ENNReal.ofReal (roundPrice M)) D ∧
      allocated D (used Finset.univ (fun j => whereSpent (s j))) ∧
      ∃ t : ℕ, ∀ k ≥ t, ∀ w ∈ {w | ∃ j, w ∈ selected m u n (s j)}, 1 ≤ D k w := by
  choose K B tK bB aB t pay using fun j => slot_funds m u n (s j) h p d (fits j)
  have v := Seven.stake_budget (I := Finset.univ) (C := K) (R := fun j => primary n (s j))
    (fun j _ => tK j) (fun w i _ j _ => sep w i j)
    (fun k hk => fair.test k (by simpa using hk)) (a := 1) le_rfl
  have x := sum_budget Finset.univ (R := used Finset.univ (fun j => whereSpent (s j)))
    (fun j _ => bB j) (by
      intro j _ k w y z l
      exact aB j k w y z fun q hq => l q ⟨j,Finset.mem_univ j,hq⟩)
  have g := Seven.combine v x.1
  rw [Finset.card_univ,Fintype.card_fin,Set.union_self,one_mul,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin] at g
  have price : 1 - (1 - ticket)^M + M • ENNReal.ofReal e ≤ ENNReal.ofReal (roundPrice M) := by
    have e' : (1 - ticket : ℝ≥0∞) = ENNReal.ofReal (7/16) := by
      unfold ticket
      rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub _ (by norm_num)]
      norm_num
    have u1 : (7/16:ℝ)^M ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have q := fair.small
    have ep := fair.pos
    have mp : (0:ℝ) ≤ M*e := by positivity
    rw [e',← ENNReal.ofReal_pow (by norm_num),← ENNReal.ofReal_one,← ENNReal.ofReal_sub _ (by positivity),
      ← ENNReal.ofReal_nsmul,← ENNReal.ofReal_add (by linarith) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold roundPrice
    rw [nsmul_eq_mul]
    linarith
  -- keep the difference as an idle reserve
  have idle := Seven.combine g (Seven.constant_budget m.matrix V
    (ENNReal.ofReal (roundPrice M) - (1 - (1 - ticket)^M + M • ENNReal.ofReal e)))
  rw [Set.union_self,add_tsub_cancel_of_le price] at idle
  refine ⟨_,idle,?_,Finset.univ.sup t,?_⟩
  · intro k w y z l
    refine congrArg (· + _) (congrArg₂ (· + ·) ?_ (x.2 k w y z l))
    refine congrArg (fun a : ℝ≥0∞ => 1-1*a) (Finset.prod_congr rfl fun j _ => ?_)
    exact congrArg (fun a : ℝ≥0∞ => 1-a) ((tK j).alloc k w y z fun q hq =>
      l q ⟨j,Finset.mem_univ j,hq.1⟩)
  · rintro k q w ⟨j,e⟩
    rcases pay j k ((Finset.le_sup (f := t) (Finset.mem_univ j)).trans q) w e with a|a
    · have z : Seven.rest Finset.univ K k w = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (tsub_eq_zero_of_le a)
      refine le_trans ?_ (le_self_add.trans le_self_add)
      change 1 ≤ 1 - 1*Seven.rest Finset.univ K k w
      rw [z]; simp
    · exact a.trans (((Finset.single_le_sum (f := fun j => B j k w)
        (fun _ _ => zero_le) (Finset.mem_univ j)).trans le_add_self).trans le_self_add)
end

/-! A plan of blocks for one target. -/
section
variable {b : Bottom} {c : ℝ} (m : Trial b c) (u : Orbit b) (n : ℕ) (x : ℤ)
  {β ρ : Type} {M : ρ → ℕ} {H : Set (Sample b)}

/-- The round r of block k was spoiled by one of its own coins. -/
def spoiled (p : Schedule b n (zone b.plan n x) (fun i : β × ρ => M i.2) H) (w : Sample b)
    (k : β) (r : ρ) : Prop :=
  ∃ j q, p.ask w ⟨(k,r),j⟩ = some q ∧ reading n m u w q

def failed (p : Schedule b n (zone b.plan n x) (fun i : β × ρ => M i.2) H) (F : Finset (Finset ρ))
    (w : Sample b) (k : β) : Prop := ∃ S ∈ F, ∀ r ∈ S, spoiled m u n x p w k r

theorem failed_cost [Fintype β] [Finite ρ] (F : Finset (Finset ρ)) {e : ℝ} (fair : ∀ r, Fair (M r) e)
    (h : ∀ k, bias b.plan.R m.η k ≤ e) (f : Funded u m) (d : Sources u m)
    (p : Schedule b n (zone b.plan n x) (fun i : β × ρ => M i.2) H) :
    ∃ E, covers m.matrix (zone b.plan n x) E
        (blockPrice F (fun r => ENNReal.ofReal (roundPrice (M r))) ^ Fintype.card β) ∧
      ∀ w ∈ H, LocalInput m u n x w → (∀ k, failed m u n x p F w k) → w ∈ E := by
  let pick (i : β × ρ) (j : Fin (M i.2)) := p.selector ⟨i,j⟩
  have cost := blocks_cost (P := m.matrix) (V := zone b.plan n x) F
    (bad := fun k r => {w | ∃ j, w ∈ selected m u n (pick (k,r) j)})
    (R := fun k r => used Finset.univ (fun j => whereSpent (pick (k,r) j)))
    (p := fun r => ENNReal.ofReal (roundPrice (M r)))
    (fun k r => round_cost m u n (fair r) h f d (pick (k,r)) (fun j => p.housed ⟨(k,r),j⟩)
      (fun w i j ne => p.primary_distinct ⟨(k,r),i⟩ w ⟨(k,r),j⟩ (by simpa using ne)))
    (by
      intro w k r k' r' ne
      apply Set.disjoint_left.mpr
      rintro z ⟨i,_,l⟩ ⟨i',_,l'⟩
      exact Set.disjoint_left.mp (p.distinct ⟨(k,r),i⟩ w ⟨(k',r'),i'⟩ ne) l l')
  refine ⟨_,cost,fun w hw loc all k => ?_⟩
  obtain ⟨S,hS,s⟩ := all k
  refine ⟨S,hS,fun r hr => ?_⟩
  obtain ⟨j,q,a,g⟩ := s r hr
  refine ⟨j,q.1,q.2.1,anchorTime q,?_,read_event n m u x loc (p.inside w hw _ q a) g⟩
  change Lift21.Schedule.issueAt b.plan n (p.issued ⟨(k,r),j⟩ w) = _
  rw [p.preserved _ hw,a]
  rfl
end

end
end Gacs.Paper.Lift21.Many
#print axioms Gacs.Paper.Lift21.Many.failed_cost
