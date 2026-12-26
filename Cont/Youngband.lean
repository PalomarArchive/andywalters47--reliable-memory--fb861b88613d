module

public import Cont.Band
public import Cont.Tintage
public import Cont.Tidy
public import Cont.Scarturn

/-! **The claims after a bare time are young or at the turn of the period**, also while conversions go on. A conversion writes the age 0, a
healed cell copies its donor, and the other calls stay in the band (`band_call`). So a claim in the growth ages is no claim of a new row. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n s : ℕ}

/-- **The band after a bare time.** -/
theorem Clean.young_band (C : Clean j z a N) (early : highN j.s ≤ s) (none : ∀ i, s ≤ i → i < s+highN j.s → bare j z (date a i))
    (fit : 2*(j.s.Q+liftN j 0 s N+1)+2*1+4 < j.s.U) :
    ∀ n, s ≤ n → n ≤ N → banded j z a (liftN j 0 s n) 1 n := by
  have H := highN_pos j
  have W := C.loose
  have two := two_le j
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro sn nN
  rcases Nat.lt_or_ge n (s+highN j.s) with nb|nb
  · exact fun k c => (none n sn nb k c).elim
  obtain ⟨n,rfl⟩ : ∃ n', n = n'+1 := ⟨n-1,by omega⟩
  intro k c
  obtain ⟨k0,kQ⟩ := claim_span c
  have now := ih n (by omega) (by omega) (by omega)
  have small (u : ℕ) (uN : u ≤ N) : liftN j 0 s u ≤ liftN j 0 s N := Nat.add_le_add_left (Nat.div_le_div_right (by omega)) _
  by_cases old : member j.A (pt j z k) (date a n)
  · have cn : claim j z k (date a n) := W.kept (k := k) (m := n) (n := n+1) (by omega) (by omega) (Nat.le_succ n) nN
      (fun i l h => by
        rcases Nat.lt_or_ge n i with q|q
        · rw [show i = n+1 by omega]; exact c.1
        · rwa [show i = n by omega]) c le_rfl (Nat.le_succ n)
    by_cases same : j.A.h (pt j z k) (date a (n+1)) = j.A.h (pt j z k) (date a n)
    · have e1 : rowAge j z a k (n+1) = rowAge j z a k n := by unfold rowAge; rw [same]
      rw [e1]
      exact (now.mono (Nat.add_le_add_left (Nat.div_le_div_right (by omega)) _)) k cn
    obtain ⟨u,C⟩ := W.call_of (k := k) (n := n) (by omega) (by omega) (by omega) nN (next_date same) (.inl old)
    have S := C.spread
    have un := C.lt
    have held : j.A.h (pt j z k) (date a n) = j.A.h (pt j z k) (date a u) := S.2.2.1 n (by omega) (by omega)
    have cu : claim j z k (date a u) := by
      unfold claim member Stage.markAt at cn ⊢
      rwa [held] at cn
    have G := band_call k0 kQ C cu c (g := liftN j 0 s u) (R := 1) (by have := small u (by omega); omega) le_rfl (by omega)
      (ih u (by omega) (by omega) (by omega))
    have up := lift_step (j := j) (g := 0) (show s ≤ u by omega) S.1
    exact G.1.imp (fun h => by push_cast at h; omega) id
  · have hk := abs_cases (k-center j.s)
    rcases W.arrives (by omega) nN k0 kQ old c with zero|⟨u,dir,l1,l2,cu,e1,_⟩
    · refine .inl ?_
      have h1 := abs_nonneg (k-center j.s)
      have h2 : (0:ℤ) ≤ (liftN j 0 s (n+1):ℤ) := Int.natCast_nonneg _
      rw [zero,Nat.cast_zero]
      linarith
    have lg := lag_pos j.s
    have G := (ih u (by omega) (by omega) (by omega)) _ cu
    have up := lift_step (j := j) (g := 0) (show s ≤ u by omega) l1
    rw [e1]
    have hm := abs_cases (mate k dir-center j.s)
    have near : |mate k dir-center j.s| ≤ |k-center j.s|+1 := by
      unfold mate at hm ⊢
      cases dir <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hm ⊢ <;> omega
    exact G.imp (fun h => by omega) id

/-- **No claim in the growth ages soon after a conversion.** The base is bare before a conversion h, and until 3.3·10¹⁵ colony widths of upper dwells
after it each claim is young, or at the last age. -/
theorem Clean.new_ages (C : Clean j z a N) (K : 4096 ≤ j.s.plan.K) (R : 10000000000000000 ≤ j.s.plan.R) (wide : 160000000000000000 ≤ j.s.Q)
    {h : ℕ} (on : hot j z a h) (late : 5000*(j.s.Q*highN j.s) ≤ h) (hn : h ≤ n) (near : n ≤ h+4800000000000000*(j.s.Q*highN j.s)) (nN : n ≤ N)
    (c : claim j z k (date a n)) : rowAge j z a k n ≤ 30000000000000000*j.s.Q ∨ j.s.U ≤ rowAge j z a k n+1 := by
  have H := highN_pos j
  have two := (stages j.s).1
  have HX : 210*highN j.s ≤ j.s.Q*highN j.s := Nat.mul_le_mul_right _ two
  have pl := period_long C.fund K
  have RQ := Nat.mul_le_mul_right j.s.Q R
  have Cn : Clean j z a n := by have := C.part (m := 0) (n := n) (by omega); rwa [Nat.add_zero] at this
  obtain ⟨r,hr⟩ : ∃ r, h = r+4000*(j.s.Q*highN j.s) := ⟨h-4000*(j.s.Q*highN j.s),by omega⟩
  have er (i : ℕ) : date (a+r) i = date a (r+i) := date_shift ..
  have P : Clean j z (a+r) (4000*(j.s.Q*highN j.s)) := C.part (by omega)
  have on1 : hot j z (a+r) (4000*(j.s.Q*highN j.s)) := by
    unfold hot at on ⊢
    rwa [er,← hr]
  have lift : liftN j 0 (r+2000*(j.s.Q*highN j.s)) n ≤ 5*(4800000000002000*j.s.Q) := by
    unfold liftN
    rw [Nat.zero_add]
    refine lag_count j ?_
    have : 4800000000002000*j.s.Q*highN j.s = 4800000000002000*(j.s.Q*highN j.s) := by ring
    omega
  have B := Cn.young_band (s := r+2000*(j.s.Q*highN j.s)) (by omega) (fun i i1 i2 => by
      obtain ⟨m,rfl⟩ : ∃ m, i = r+m := ⟨i-r,by omega⟩
      rw [← er]
      exact P.rowsites.before (by unfold reachN; omega) le_rfl on1 (by unfold burst; omega)) (by omega) n (by omega) le_rfl k c
  obtain ⟨k0,kQ⟩ := claim_span c
  have hk := abs_cases (k-center j.s)
  have ec : center j.s = ((j.s.Q/2:ℕ):ℤ) := by unfold center; omega
  rcases B with x|x
  · left; omega
  · exact .inr x

end
end Gacs.Paper.SteadyBirth
