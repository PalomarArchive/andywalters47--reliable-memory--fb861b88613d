module

public import Cont.Crossing

/-! **Every whole row rolls over.** A whole row in a clean strip, whatever ages and retire bits it has at the start, breaks up or is
YOUNG at some date: all its pitches in the first Q ages of a period, the middle pitch in the first half. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m m₀ T M : ℕ}

/-- All pitches in the first Q ages, the middle one in the first half of them. -/
def young (j : Stage p d) (z : ℤ) (a i : ℕ) : Prop :=
  (∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z a k i ≤ j.s.Q) ∧ 2*rowAge j z a (center j.s) i ≤ j.s.Q+2

theorem age_top (j : Stage p d) (z : ℤ) (a : ℕ) (k : ℤ) (n : ℕ) : rowAge j z a k n < j.s.U :=
  (j.A.F (j.A.h (pt j z k) (date a n))).age.isLt

theorem site_trunc {x : ℤ} (S : Ext.Site j x a N) {N' : ℕ} (le : N' ≤ N) : Ext.Site j x a N' :=
  ⟨S.fund,S.warm,fun y hy v lo hi => S.tests y hy v lo (hi.trans (date_le.mpr le))⟩

/-- **The profile of a whole row.** At the distance D from a pitch in the last M ages: in the last M+D ages, or in the first D. -/
theorem profile {i : ℕ} (w : whole j z a i) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (high : j.s.U ≤ rowAge j z a k i+M) (D : ℕ) :
    ∀ k' : ℤ, 0 ≤ k' → k' < j.s.Q → |k'-k| ≤ D → rowAge j z a k' i ≤ D ∨ j.s.U ≤ rowAge j z a k' i+M+D := by
  have two := two_le j
  induction D with
  | zero =>
    intro k' _ _ h
    have := abs_cases (k'-k)
    have e : k' = k := by omega
    subst e
    exact .inr (by omega)
  | succ D ih =>
    intro k' k0' kQ' h
    have := abs_cases (k'-k)
    rcases le_or_gt |k'-k| (D:ℤ) with q|q
    · rcases ih k' k0' kQ' q with r|r
      · exact .inl (by omega)
      · exact .inr (by omega)
    rcases lt_or_ge k k' with r|r
    · have pr := pair_ages (w (k'-1) (by omega) (by omega))
      rw [sub_add_cancel] at pr
      have h1 := abs_cases (k'-1-k)
      have i1 := ih (k'-1) (by omega) (by omega) (by omega)
      have t1 := age_top j z a (k'-1) i
      have t2 := age_top j z a k' i
      unfold stepIn at pr
      rcases lt_or_ge (k'-1) (center j.s) with c|c
      · have := pr.1 c; omega
      · have := pr.2 c; omega
    · have pr := pair_ages (w k' (by omega) (by omega))
      have h1 := abs_cases (k'+1-k)
      have i1 := ih (k'+1) (by omega) (by omega) (by omega)
      have t1 := age_top j z a (k'+1) i
      have t2 := age_top j z a k' i
      unfold stepIn at pr
      rcases lt_or_ge k' (center j.s) with c|c
      · have := pr.1 c; omega
      · have := pr.2 c; omega

/-- **From a high pitch on:** the row is young at some date, or it stays tall. -/
theorem tall_or_young (W : Window j z a N) (early : highN j.s ≤ m₀) (row : ∀ i, m₀ ≤ i → i ≤ N → whole j z a i)
    (cold : ∀ i, m₀ ≤ i → i ≤ N → ∀ k : ℤ, 0 ≤ k → k < j.s.Q → (j.A.F (j.A.h (pt j z k) (date a i))).frozen.val = 0)
    (k0 : 0 ≤ k) (kQ : k < j.s.Q) (high : j.s.U ≤ rowAge j z a k m₀+1402*j.s.Q) (no : ∀ i, m₀ ≤ i → i ≤ N → ¬young j z a i) :
    ∀ i, m₀ ≤ i → i ≤ N → (∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z a k i ≤ j.s.Q ∨ j.s.U ≤ rowAge j z a k i+1403*j.s.Q) ∧
      ∃ k : ℤ, 0 ≤ k ∧ k < j.s.Q ∧ j.s.U ≤ rowAge j z a k i+1403*j.s.Q := by
  have two := two_le j
  have B := big_age W.fund
  have ec : center j.s = ((j.s.Q/2:ℕ):ℤ) := by unfold center; omega
  intro i mi
  induction i, mi using Nat.le_induction with
  | base =>
    intro mN
    refine ⟨fun k' k0' kQ' => ?_,k,k0,kQ,by omega⟩
    have := abs_cases (k'-k)
    have := profile (M := 1402*j.s.Q) (row m₀ le_rfl mN) k0 kQ high j.s.Q k' k0' kQ' (by omega)
    omega
  | succ i mi ih =>
    intro iN
    obtain ⟨sp,k₁,k10,k1Q,hk⟩ := ih (by omega)
    have near : ∀ k' : ℤ, 0 ≤ k' → k' < j.s.Q → ∀ D : ℕ, |k'-k₁| ≤ D → rowAge j z a k' i ≤ D ∨ j.s.U ≤ rowAge j z a k' i+1403*j.s.Q := by
      intro k' k0' kQ' D hD
      have := profile (M := 1403*j.s.Q) (row i mi (by omega)) k10 k1Q hk D k' k0' kQ' hD
      have h2 := abs_cases (k'-k₁)
      have p2 := profile (M := 1403*j.s.Q) (row i mi (by omega)) k10 k1Q hk (j.s.Q-1) k' k0' kQ' (by omega)
      have := sp k' k0' kQ'
      omega
    have st : ∀ k' : ℤ, 0 ≤ k' → k' < j.s.Q → rowAge j z a k' (i+1) = rowAge j z a k' i ∨ rowAge j z a k' (i+1) = rowAge j z a k' i+1 ∨
        (rowAge j z a k' (i+1) = 0 ∧ rowAge j z a k' i+1 = j.s.U) := fun k' k0' kQ' =>
      W.age_walk (by omega) iN k0' kQ' (whole.claims (row i mi (by omega)) k0' kQ') (whole.claims (row (i+1) (by omega) iN) k0' kQ')
        (cold i mi (by omega) k' k0' kQ')
    have new : ∀ k' : ℤ, 0 ≤ k' → k' < j.s.Q → rowAge j z a k' (i+1) ≤ j.s.Q ∨ j.s.U ≤ rowAge j z a k' (i+1)+1403*j.s.Q := by
      intro k' k0' kQ'
      have h2 := abs_cases (k'-k₁)
      have := near k' k0' kQ' (j.s.Q-1) (by omega)
      have := st k' k0' kQ'
      omega
    refine ⟨new,?_⟩
    by_contra none
    push Not at none
    refine no (i+1) (by omega) iN ⟨fun k' k0' kQ' => (new k' k0' kQ').resolve_right (by have := none k' k0' kQ'; omega),?_⟩
    have c0 : 0 ≤ center j.s := by omega
    have cQ : center j.s < j.s.Q := by omega
    have h2 := abs_cases (center j.s-k₁)
    have a1 := near (center j.s) c0 cQ (j.s.Q/2) (by omega)
    have a2 := st (center j.s) c0 cQ
    have a3 := none (center j.s) c0 cQ
    omega

/-- **A row with a high pitch rolls over.** -/
theorem rolls_high (W : Window j z a N) (early : highN j.s ≤ m₀) (late : j.s.Q*(266*highN j.s) ≤ m₀) (row : ∀ i, m₀ ≤ i → i ≤ N → whole j z a i)
    (cold : ∀ i, m₀ ≤ i → i ≤ N → ∀ k : ℤ, 0 ≤ k → k < j.s.Q → (j.A.F (j.A.h (pt j z k) (date a i))).frozen.val = 0)
    (sites : armSites j z a N) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (high : j.s.U ≤ rowAge j z a k m₀+1402*j.s.Q) (long : m₀+passN j ≤ N) :
    ∃ i, m₀ ≤ i ∧ i ≤ N ∧ young j z a i := by
  by_contra no
  push Not at no
  have key := tall_or_young W early row cold k0 kQ high no
  have H : Tall j z a m₀ N := ⟨row,cold,fun i x y => (key i x y).1⟩
  obtain ⟨k,k0,kQ,h⟩ := (key N (by omega) le_rfl).2
  have := H.passes W early late (by omega) sites k0 kQ long le_rfl
  have := big_age W.fund
  have := two_le j
  omega

/-- The dates in which a whole row rolls over. -/
def rollN (j : Stage p d) : ℕ := (132*(j.s.U-1402*j.s.Q)+1550*j.s.Q+1300)*highN j.s+passN j

/-- **Every whole row rolls over**, or it breaks up. -/
theorem rolls (W : Window j z a N) (early : highN j.s ≤ m₀) (late : j.s.Q*(266*highN j.s) ≤ m₀) (row : ∀ i, m₀ ≤ i → i ≤ N → whole j z a i)
    (cold : ∀ i, m₀ ≤ i → i ≤ N → ∀ k : ℤ, 0 ≤ k → k < j.s.Q → (j.A.F (j.A.h (pt j z k) (date a i))).frozen.val = 0)
    (sites : armSites j z a N) (long : m₀+rollN j ≤ N) : ∃ i, m₀ ≤ i ∧ i ≤ N ∧ young j z a i := by
  have B := big_age W.fund
  have two := two_le j
  unfold rollN at long
  generalize eC : (132*(j.s.U-1402*j.s.Q)+1550*j.s.Q+1300)*highN j.s = C at long
  by_cases ex : ∃ i, m₀ ≤ i ∧ i ≤ m₀+C ∧ ∃ k : ℤ, 0 ≤ k ∧ k < j.s.Q ∧ j.s.U ≤ rowAge j z a k i+1402*j.s.Q
  · obtain ⟨i,mi,iC,k,k0,kQ,h⟩ := ex
    obtain ⟨i',x,y,yg⟩ := rolls_high W (m₀ := i) (by omega) (by omega) (fun i' x => row i' (by omega)) (fun i' x => cold i' (by omega)) sites
      k0 kQ h (by omega)
    exact ⟨i',by omega,y,yg⟩
  exfalso
  push Not at ex
  have L : Lined j z a m₀ (m₀+C) := ⟨fun i x y k k0 kQ => ⟨whole.claims (row i x (by omega)) k0 kQ,cold i x (by omega) k k0 kQ,.inr (by
      have := ex i x y k k0 kQ
      unfold rowAge at this
      omega)⟩,fun i x y => .inr fun k k0 kQ => by have := ex i x y k k0 kQ; omega⟩
  have := (W.trunc (N' := m₀+C) (by omega)).row_climbs L early (fun b k kQ => site_trunc (sites b k kQ) (by omega)) (A := j.s.U-1402*j.s.Q-1) (k := 0) (n := m₀+C)
    (by omega) (by omega) (by
      rw [← eC]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) le_rfl
  have := ex (m₀+C) (by omega) le_rfl 0 le_rfl (by omega)
  rw [Nat.cast_zero] at *
  omega

end
end Gacs.Paper.SteadyBirth
