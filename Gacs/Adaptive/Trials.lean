module

public import Gacs.Adaptive.Union
public import Mathlib.Tactic.Positivity

/-! A tail bound for the probabilistic part of the growth argument.
We charge a whole family of trials without summing over subsets chosen
after seeing the trial outcomes. The geometric facts needed to supply
these trials in Gács's construction are separate. -/

@[expose] public section

namespace Gacs.Adaptive
open Strong MeasureTheory
open scoped Classical
noncomputable section

variable {X I J : Type} {q N g : ℕ} {P : Table q} {S : Finset I}
  {K : I → Capital q} {U : I → History q → Prop}

def discount (F : Capital q) : Capital q := fun h => (1/2) * (1 + F h)

def tailPrice (S : Finset I) (K : I → Capital q) (g : ℕ) : Capital q :=
  fun h => 2^g * ∏ i ∈ S, discount (K i) h

/-- Each failed attempt pays at least one. A possible growth step
pays at least a half. The maximum allowed number of growth steps
sets the multiplier, without identifying their positions in advance. -/
theorem tail_paid (f : ∀ i ∈ S, Fair P N (K i)) (h : History q)
    (bad : ∃ A ⊆ S, A.card ≤ g ∧ ∀ i ∈ S, i ∉ A → 1 ≤ K i h) :
    1 ≤ tailPrice S K g h := by
  obtain ⟨A,sub,small,paid⟩ := bad
  have b : (∏ i ∈ S, if i ∈ A then (1/2:ℝ) else 1) ≤
      ∏ i ∈ S, discount (K i) h := by
    apply Finset.prod_le_prod₀
    · intro i _
      split <;> norm_num
    intro i hi
    unfold discount
    split
    · linarith [(f i hi).nonneg h]
    · rename_i no
      linarith [paid i hi no]
  have eq : S.filter (fun i => i ∈ A) = A := by
    ext i
    exact Finset.mem_filter.trans ⟨And.right,fun hi => ⟨sub hi,hi⟩⟩
  rw [← Finset.prod_filter, eq, Finset.prod_const] at b
  calc
    (1:ℝ) = 2^g * (1/2:ℝ)^g := by rw [← mul_pow]; norm_num
    _ ≤ tailPrice S K g h := mul_le_mul_of_nonneg_left
      ((pow_le_pow_of_le_one (by norm_num) (by norm_num) small).trans b) (by positivity)

/-- Every trial with failure reserve at most 31/32 discounts the
overall cost by at least a factor 63/64. -/
theorem tail_initial (f : ∀ i ∈ S, Fair P N (K i)) (small : ∀ i ∈ S, K i [] ≤ 31/32)
    (g : ℕ) : tailPrice S K g [] ≤ 2^g * (63/64:ℝ)^S.card := by
  unfold tailPrice
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Finset.prod_const]
  apply Finset.prod_le_prod₀
  · intro i hi
    unfold discount
    linarith [(f i hi).nonneg []]
  · intro i hi
    unfold discount
    linarith [small i hi]

/-- Disjoint uses of the underlying letters justify multiplying
discounts, without an independence assumption about macroscopic steps. -/
theorem tail_fair (f : ∀ i ∈ S, Fair P N (K i))
    (use : ∀ i ∈ S, Uses N (K i) (U i))
    (dis : ∀ h : History q, h.length < N → ∀ i ∈ S, ∀ j ∈ S, U i h → U j h → i = j)
    (g : ℕ) : Fair P N (tailPrice S K g) := by
  have discount_fair (i : I) (hi : i ∈ S) : Fair P N (discount (K i)) :=
    times (fixed (by norm_num)) (plus (fixed zero_le_one) (f i hi))
      (fun _ _ => Or.inl fun _ => rfl)
  have use_d (i : I) (hi : i ∈ S) : Uses N (discount (K i)) (U i) := by
    intro h t no b
    unfold discount
    rw [use i hi h t no]
  exact times (fixed (by positivity)) (simultaneous discount_fair use_d dis)
    (fun _ _ => Or.inl fun _ => rfl)

variable {A : I → Finset J} {L : I → J → Capital q}
  {V : I → J → History q → Prop}

/-- A collection of up to four adverse tests per trial suffices.
Each is priced at most 9/16, each change has a unique owner known before
the reveal, and on the event all but at most g trials have a paid adverse
test. The bound holds on an infinite lattice, for any finite horizon.
The event can include absence of damage. We do not condition on it. -/
theorem growth_tail {μ : Measure (Path X q)} {v : View X} {a : Word q}
    (run : Runs v P a μ) {p : Plan X q} (fr : Fresh p) {B : Set (Path X q)}
    (hb : Past (p.time []) B) (size : ∀ i ∈ S, (A i).card ≤ 4)
    (fair : ∀ i ∈ S, ∀ j ∈ A i, Fair P N (L i j))
    (cheap : ∀ i ∈ S, ∀ j ∈ A i, L i j [] ≤ 9/16)
    (use : ∀ i ∈ S, ∀ j ∈ A i, Uses N (L i j) (V i j))
    (dis : ∀ h : History q, h.length < N → ∀ i ∈ S, ∀ j ∈ A i, ∀ k ∈ S, ∀ l ∈ A k,
      V i j h → V k l h → i = k ∧ j = l)
    (E : Set (Path X q)) (me : MeasurableSet E)
    (witness : ∀ h : History q, h.length = N → ∀ w ∈ cell p B h, w ∈ E →
      ∃ D ⊆ S, D.card ≤ g ∧ ∀ i ∈ S, i ∉ D → ∃ j ∈ A i, 1 ≤ L i j h) :
    μ.real (B ∩ E) ≤ μ.real B * (2^g * (63/64:ℝ)^S.card) := by
  let K (i : I) := anyPrice (A i) (L i)
  let U (i : I) (h : History q) := ∃ j ∈ A i, V i j h
  have f (i : I) (hi : i ∈ S) : Fair P N (K i) :=
    (any_fair (fair i hi) (use i hi) fun h t j hj l hl v w =>
      (dis h t i hi j hj i hi l hl v w).2).toFair
  have use' (i : I) (hi : i ∈ S) : Uses N (K i) (U i) := by
    intro h t no b
    unfold K anyPrice
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    have n : ¬V i j h := fun e => no ⟨j,hj,e⟩
    simp only [trunc,use i hi j hj h t n]
  have unique (h : History q) (t : h.length < N) (i : I) (hi : i ∈ S) (k : I) (hk : k ∈ S)
      (x : U i h) (y : U k h) : i = k := by
    obtain ⟨j,hj,v1⟩ := x
    obtain ⟨l,hl,v2⟩ := y
    exact (dis h t i hi j hj k hk l hl v1 v2).1
  have init (i : I) (hi : i ∈ S) : K i [] ≤ 31/32 := (four (size i hi) (cheap i hi)).le
  apply le_trans _ (mul_le_mul_of_nonneg_left (tail_initial f init g) measureReal_nonneg)
  apply price run fr hb (tail_fair f use' unique g) E me
  intro h len w mem bad
  obtain ⟨D,sub,ct,d⟩ := witness h len w mem bad
  exact tail_paid f h ⟨D,sub,ct,fun i hi no => (any_paid (d i hi no)).ge⟩

end
end Gacs.Adaptive
