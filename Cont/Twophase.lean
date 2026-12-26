module

public import Cont.Halfclock

/-! **A high row comes to the last age, with nothing known on the outer arm.** The arm on the side b₀ is as old as the row. The arm on the other
side holds the row only while its first cell is one age behind the end member. Until the first date n₁ of this kind it does not
count. From n₁ on it is as old as the row. So two rounds are enough. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m : ℕ} {m₀ M c n₁ : ℕ} {b b₀ : Bool}

/-- The pitch of the end member on the side b. -/
def endPitch (j : Stage p d) (b : Bool) : ℕ := if b then j.s.Q-1 else 0

theorem endPitch_lt (j : Stage p d) (b : Bool) : endPitch j b < j.s.Q := by
  have := two_le j
  unfold endPitch; split <;> omega

theorem end_age (j : Stage p d) (z : ℤ) (a : ℕ) (b : Bool) (n : ℕ) :
    Ext.ageAt j (endOf j z b) b a 0 n = rowAge j z a ((endPitch j b:ℕ):ℤ) n := by
  have two := two_le j
  have e : Ext.spot j (endOf j z b) b ((0:ℕ):ℤ) = pt j z ((endPitch j b:ℕ):ℤ) := by
    unfold Ext.spot endOf pt endPitch
    cases b
    · simp
    · simp only [ite_true]
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
  unfold Ext.ageAt
  rw [e]
  rfl

/-- The first cell of the arm on the side b holds the end member at date i. -/
def holds (j : Stage p d) (z : ℤ) (a : ℕ) (b : Bool) (i : ℕ) : Prop :=
  j.s.Q < rowAge j z a ((endPitch j b:ℕ):ℤ) i ∧ Ext.onAt j (endOf j z b) b a 1 i ∧
    rowAge j z a ((endPitch j b:ℕ):ℤ) i = Ext.ageAt j (endOf j z b) b a 1 i+1

/-- **From a date on which it holds the end member, the first cell of an arm is as old as the row.** -/
theorem Tallm.first_keeps (T : Tallm j z a m₀ N M) (W : Window j z a N) (early : highN j.s ≤ m₀) (late : j.s.Q*(266*highN j.s) ≤ m₀)
    (sites : armSites j z a N) (row : ∀ k : ℕ, k < j.s.Q → j.s.U ≤ virt j z a (k:ℤ) m₀+c) (small : growAt j.s+c+2 ≤ j.s.U)
    (n0 : m₀+highN j.s ≤ n₁) (h : holds j z a b n₁) : ∀ n, n₁ ≤ n → n ≤ N → Ext.onAt j (endOf j z b) b a 1 n →
      growAt j.s-j.s.Q < Ext.ageAt j (endOf j z b) b a 1 n → j.s.U-(c+1) ≤ Ext.ageAt j (endOf j z b) b a 1 n := by
  have H1 : 1 ≤ highN j.s := (low_pos j.s).trans_le (low_high j.s)
  have B := big_age W.fund
  have two := two_le j
  have old : ∀ i, m₀ ≤ i → i ≤ N → j.s.Q < rowAge j z a ((endPitch j b:ℕ):ℤ) i → j.s.U ≤ rowAge j z a ((endPitch j b:ℕ):ℤ) i+c := fun i x y q => by
    have h1 := row _ (endPitch_lt j b)
    have h2 := T.mono W early (i := m₀) (i' := i) (k := ((endPitch j b:ℕ):ℤ)) le_rfl x y (by omega) (by have := endPitch_lt j b; omega)
    rw [virt_high q] at h2
    omega
  have S : Ext.Site j (Ext.spot j (endOf j z b) b ((1:ℕ):ℤ)) a N := sites b 1 (by omega)
  intro n l
  induction n, l using Nat.le_induction with
  | base =>
    intro nN _ _
    have := old n₁ (by omega) nN h.1
    have := h.2.2
    omega
  | succ n l ih =>
    intro nN on ab
    by_cases on0 : Ext.onAt j (endOf j z b) b a 1 n
    · have e := Ext.gap_empty (sites b) (by omega) (by omega) on0
      have s := S.single nN (Ext.wing_arm on0.1) (Ext.wing_arm on.1)
      have k := (S.keeps (m := n) (n := n+1) (by omega) nN fun i x y => by
        rcases (by omega : i = n ∨ i = n+1) with rfl|rfl
        · exact Ext.wing_arm on0.1
        · exact Ext.wing_arm on.1).2
      have := ih (by omega) on0
      unfold Ext.ageAt at *
      omega
    · obtain ⟨_,i,i1,i2,who,same⟩ := (Ext.strip (sites b)).born 1 n le_rfl (by omega) nN on0 on
      rcases who with on1|⟨_,_⟩
      · exact ((Ext.strip (sites b)).zero i on1).elim
      · rw [Nat.sub_self,end_age] at same
        have := old i (by omega) (by omega) (by omega)
        omega

/-- The dates in which a row at most c ages below the last one is topped. -/
def twoN (j : Stage p d) (c : ℕ) : ℕ := 2*topM j (c+j.s.Q+2)+j.s.Q*(534*highN j.s)+2*highN j.s

/-- **Two rounds.** -/
theorem Tallm.top_two (T : Tallm j z a m₀ N M) (W : Window j z a N) (early : highN j.s ≤ m₀) (late : j.s.Q*(266*highN j.s) ≤ m₀)
    (sites : armSites j z a N) (row : ∀ k : ℕ, k < j.s.Q → j.s.U ≤ virt j z a (k:ℤ) m₀+c) (c1 : 1 ≤ c) (small : growAt j.s+c+j.s.Q+4 ≤ j.s.U)
    (cM : c+j.s.Q+2 ≤ M)
    (arm : ∀ m n, m₀ ≤ n → n ≤ N → Ext.aboveAt j (endOf j z b₀) b₀ (growAt j.s-j.s.Q) a m n →
      j.s.U ≤ Ext.ageAt j (endOf j z b₀) b₀ a m n+(c+j.s.Q+2))
    (ln : m₀+twoN j c ≤ n) (nN : n ≤ N) : topped j z a n := by
  have H1 : 1 ≤ highN j.s := (low_pos j.s).trans_le (low_high j.s)
  have B := big_age W.fund
  have two := two_le j
  unfold twoN at ln
  have cut {N' : ℕ} (l : N' ≤ N) {m₁ : ℕ} (h : m₀ ≤ m₁) : Tallm j z a m₁ N' M :=
    ⟨T.far,T.room,T.above,fun i x y => T.row i (by omega) (by omega),fun i x y => T.cold i (by omega) (by omega),fun i x y => T.split i (by omega) (by omega)⟩
  have row' {m₁ : ℕ} (h : m₀ ≤ m₁) (l : m₁ ≤ N) : ∀ k : ℕ, k < j.s.Q → j.s.U ≤ virt j z a (k:ℤ) m₁+(c+j.s.Q+2) := fun k kQ => by
    have h1 := row k kQ
    have h2 := T.mono W early (i := m₀) (i' := m₁) (k := (k:ℤ)) le_rfl h l (by omega) (by omega)
    omega
  have sit {N' : ℕ} (l : N' ≤ N) : armSites j z a N' := fun b k kQ => site_trunc (sites b k kQ) l
  -- while the outer arm does not hold the end, only the arm on the side b₀ counts
  have first : ∀ n, m₀+highN j.s+topM j (c+j.s.Q+2) ≤ n → n ≤ N → (∀ i, m₀+highN j.s ≤ i → i ≤ n → ¬holds j z a (!b₀) i) → topped j z a n := by
    intro n l nN no k k0 kQ
    refine (cut nN (m₁ := m₀+highN j.s) (by omega)).top_by (fun b => b = b₀) (W.trunc nN) (by omega) (by omega) (sit nN) (fun b nb i x y hi on le => ?_)
      (c := c+j.s.Q+2) (by omega) cM (row' (by omega) (by omega)) (fun b e m i x y ab => ?_) k0 kQ (by omega) le_rfl
    · obtain rfl : b = !b₀ := by cases b <;> cases b₀ <;> simp_all
      by_contra more
      exact no i x y ⟨hi,on,le_antisymm le (Nat.lt_of_not_le more)⟩
    · subst e; exact arm m i (by omega) (by omega) ab
  by_cases ex : ∃ i, m₀+highN j.s ≤ i ∧ i ≤ n ∧ holds j z a (!b₀) i
  swap
  · push Not at ex
    exact first n (by omega) nN ex
  have sp := Nat.find_spec ex
  have least := fun i h => Nat.find_min ex (m := i) h
  generalize Nat.find ex = n₁ at sp least
  obtain ⟨l1,l2,ho⟩ := sp
  by_cases far : n₁ ≤ m₀+highN j.s+topM j (c+j.s.Q+2)
  · -- the second round
    have keep := T.first_keeps W early late sites row (by omega) l1 ho
    have lag := Ext.lag_out (r := n₁) (G := j.s.U-(c+1)) (sites (!b₀)) (by omega) (by omega) keep
    intro k k0 kQ
    refine (cut nN (m₁ := n₁+j.s.Q*(534*highN j.s)) (by omega)).top_by (fun _ => True) (W.trunc nN) (by omega) (by omega) (sit nN)
      (fun b nb => (nb trivial).elim)
      (c := c+j.s.Q+2) (by omega) cM (row' (by omega) (by omega)) (fun b _ m i x y ab => ?_) k0 kQ (by omega) le_rfl
    by_cases e : b = b₀
    · subst e; exact arm m i (by omega) (by omega) ab
    · obtain rfl : b = !b₀ := by cases b <;> cases b₀ <;> simp_all
      have m0 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl|h
        · exact ((Ext.strip (sites (!b₀))).zero i ab.1).elim
        · exact h
      have mQ : m ≤ j.s.Q := by
        have := (Ext.wing_far ab.1.1).2
        have := ab.1.2
        omega
      have mm := Nat.mul_le_mul_right (534*highN j.s) mQ
      have := lag m m0 i (by omega) (by omega) ab.1 ab.2
      omega
  · -- topped before the first contact
    have t0 := first (n₁-1) (by omega) (by omega) fun i x y h => least i (by omega) ⟨x,by omega,h⟩
    intro k k0 kQ
    have v : j.s.U-1 ≤ virt j z a k (n₁-1) := by
      unfold virt
      split_ifs with q
      · exact le_rfl
      · have := t0 k k0 kQ; omega
    have v' := T.mono W early (i := n₁-1) (i' := n) (by omega) (by omega) nN k0 kQ
    have t : rowAge j z a k n < j.s.U := (j.A.F (j.A.h (pt j z k) (date a n))).age.isLt
    unfold virt at v v'
    split_ifs at v v' <;> omega

end
end Gacs.Paper.SteadyBirth
