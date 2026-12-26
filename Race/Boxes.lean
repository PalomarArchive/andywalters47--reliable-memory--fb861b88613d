module

public import Race.Group

/-! Two counts used for one block of growth.

`few_boxes`: homes which hold at least m cells through a recount of length at least h occupy disjoint
boxes, so a region of fixed shape sees only a fixed number of such recounts. This bounds the coins of a
round without any reference to the height.

`handed`: a home which is handed on at most once per class moves by at most twice the sum of the reaches,
and the reaches of all classes up to the top add up to at most `4*top`, where `top` is the longest arm. -/

@[expose] public section

namespace Gacs.Paper.Race.Boxes

/-- A box of cells and dates, given by its first cell and date. -/
structure Box where
  cell : ℤ
  wide : ℕ
  date : ℕ
  long : ℕ

def Box.has (b : Box) (x : ℤ) (t : ℕ) : Prop :=
  b.cell ≤ x ∧ x < b.cell+b.wide ∧ b.date ≤ t ∧ t < b.date+b.long

theorem hit {m : ℕ} (m0 : 0 < m) (a : ℤ) {w : ℕ} (le : m ≤ w) :
    ∃ i : ℤ, a ≤ i*m ∧ i*m < a+w ∧ ∀ L U : ℤ, L ≤ a → a+w ≤ U → L/m ≤ i ∧ i ≤ U/m := by
  have mz : (0:ℤ) < m := by exact_mod_cast m0
  refine ⟨-(-a/m),?_,?_,fun L U l u => ⟨?_,?_⟩⟩
  · have := Int.ediv_mul_le (-a) mz.ne'
    linarith [neg_mul (-a/(m:ℤ)) (m:ℤ)]
  · have := Int.lt_ediv_add_one_mul_self (-a) mz
    have w' : (m:ℤ) ≤ w := by exact_mod_cast le
    nlinarith
  · have g : a ≤ -(-a/m)*m := by
      have := Int.ediv_mul_le (-a) mz.ne'
      linarith [neg_mul (-a/(m:ℤ)) (m:ℤ)]
    exact (Int.ediv_le_ediv mz (l.trans g)).trans (Int.mul_ediv_cancel _ mz.ne').le
  · have g : -(-a/m)*m ≤ U := by
      have := Int.lt_ediv_add_one_mul_self (-a) mz
      have w' : (m:ℤ) ≤ w := by exact_mod_cast le
      nlinarith
    exact (Int.mul_ediv_cancel _ mz.ne').ge.trans (Int.ediv_le_ediv mz g)

theorem few_boxes {ι : Type} (I : Finset ι) (b : ι → Box) {m h X T : ℕ} (m0 : 0 < m) (h0 : 0 < h)
    (L : ℤ) (S : ℕ)
    (big : ∀ i ∈ I, m ≤ (b i).wide ∧ h ≤ (b i).long)
    (inside : ∀ i ∈ I, L ≤ (b i).cell ∧ (b i).cell+(b i).wide ≤ L+X*m ∧
      S ≤ (b i).date ∧ (b i).date+(b i).long ≤ S+T*h)
    (apart : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x t, (b i).has x t → ¬(b j).has x t) :
    I.card ≤ (X+1)*(T+1) := by
  classical
  have mz : (m:ℤ) ≠ 0 := by exact_mod_cast m0.ne'
  have hz : (h:ℤ) ≠ 0 := by exact_mod_cast h0.ne'
  have pick (i : ι) (hi : i ∈ I) : ∃ p : ℤ × ℤ, p ∈ Finset.Icc (L/m) (L/m+X) ×ˢ Finset.Icc ((S:ℤ)/h) ((S:ℤ)/h+T) ∧
      ∃ t : ℕ, (t:ℤ) = p.2*h ∧ (b i).has (p.1*m) t := by
    obtain ⟨a,a1,a2,a3⟩ := hit m0 (b i).cell (big i hi).1
    obtain ⟨c,c1,c2,c3⟩ := hit h0 ((b i).date:ℤ) (big i hi).2
    obtain ⟨g1,g2,g3,g4⟩ := inside i hi
    have x := a3 L (L+X*m) g1 (by exact_mod_cast g2)
    have y := c3 S (S+T*h) (by exact_mod_cast g3) (by exact_mod_cast g4)
    rw [Int.add_mul_ediv_right _ _ mz] at x
    rw [Int.add_mul_ediv_right _ _ hz] at y
    refine ⟨(a,c),Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr x,Finset.mem_Icc.mpr y⟩,(c*h).toNat,
      Int.toNat_of_nonneg (by omega),a1,a2,?_,?_⟩ <;> omega
  choose! p mem t time has using pick
  have card := Finset.card_le_card_of_injOn p mem (by
    intro i hi j hj e
    by_contra ne
    have tt : t i = t j := by have := time i hi; have := time j hj; rw [e] at *; omega
    refine apart i hi j hj ne _ _ (has i hi) ?_
    rw [e,tt]
    exact has j hj)
  refine card.trans_eq ?_
  rw [Finset.card_product,Int.card_Icc,Int.card_Icc]
  congr 1 <;> omega

/-- The reach of a home with k digits: less than `2^k`, and never above the longest arm. -/
def arm (top k : ℕ) : ℕ := min (2^k) top

/-- The reaches of all classes up to c, when class c starts at no more than two longest arms. -/
theorem arms {top c : ℕ} (cap : 2^c ≤ 4*top) : ∑ k ∈ Finset.range (c+1), arm top k ≤ 4*top := by
  have geo (n : ℕ) : ∑ k ∈ Finset.range n, arm top k ≤ 2^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,pow_succ]
      have : arm top n ≤ 2^n := min_le_left _ _
      omega
  have one (k) : arm top k ≤ top := min_le_right _ _
  rcases c with _|_|_|c
  · simpa using (one 0).trans (by omega)
  · rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero]
    have := one 0; have := one 1; omega
  · rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero]
    have := one 0; have := one 1; have := one 2; omega
  · rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ]
    have a := geo (c+1)
    have b := one (c+1); have d := one (c+2); have e := one (c+3)
    have f : 2^(c+3) = 4*2^(c+1) := by ring
    change 2^(c+3) ≤ _ at cap
    change ∑ k ∈ Finset.range (c+1), arm top k + arm top (c+1) + arm top (c+2) + arm top (c+3) ≤ _
    omega

/-- Handed on along strictly rising classes: each step costs the two reaches. -/
theorem handed {top c : ℕ} (cap : 2^c ≤ 4*top) (n : ℕ) (cls : ℕ → ℕ) (site : ℕ → ℤ)
    (rise : ∀ i < n, cls i < cls (i+1)) (last : cls n ≤ c)
    (step : ∀ i < n, |site (i+1)-site i| ≤ arm top (cls i)+arm top (cls (i+1))) :
    |site n-site 0|+arm top (cls n) ≤ 8*top := by
  have main : ∀ i ≤ n, |site i-site 0|+arm top (cls i) ≤
      2*∑ k ∈ Finset.range (cls i+1), (arm top k:ℤ) := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [sub_self,abs_zero,Finset.sum_range_succ]
      have : (0:ℤ) ≤ ∑ k ∈ Finset.range (cls 0), (arm top k:ℤ) := Finset.sum_nonneg fun _ _ => by positivity
      have : (0:ℤ) ≤ arm top (cls 0) := by positivity
      omega
    | succ i ih =>
      intro le
      have a := ih (by omega)
      have b := step i (by omega)
      have t := abs_sub_le (site (i+1)) (site i) (site 0)
      have m : ∑ k ∈ Finset.range (cls i+1), (arm top k:ℤ) ≤ ∑ k ∈ Finset.range (cls (i+1)), (arm top k:ℤ) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.mpr (rise i (by omega))) fun _ _ _ => by positivity
      rw [Finset.sum_range_succ]
      omega
  have a := main n le_rfl
  have b : ∑ k ∈ Finset.range (cls n+1), arm top k ≤ 4*top :=
    (Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))).trans (arms cap)
  have b' : ∑ k ∈ Finset.range (cls n+1), (arm top k:ℤ) ≤ 4*top := by exact_mod_cast b
  omega

end Gacs.Paper.Race.Boxes
#print axioms Gacs.Paper.Race.Boxes.few_boxes
#print axioms Gacs.Paper.Race.Boxes.handed
