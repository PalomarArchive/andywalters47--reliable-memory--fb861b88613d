module

public import Cont.Topward
public import Cont.Shortopen
public import Cont.Bidrow
public import Cont.Sizes
public import Cont.Links

/-! **A base which is still read with an old capture had an early start.** The base bids at T with a capture from the first dates of the
strip. Then no turn of its row was seen in the strip, so a settled low row stands within the short opening. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

section any
variable {p : Design} {d : ℝ} {j : Stage p d} {z : ℤ} {a N n m : ℕ} {lo : Time}

/-- **A short opening, or a turn which is captured.** -/
theorem Clean.short_or_seen (C : Clean j z a N) (A : armSites j z a N) (dry : j.rimClear z lo (date a N)) (l : lo+j.s.high < date a 0)
    (K : 4096 ≤ j.s.plan.K) (wide : 160000000000000000 ≤ j.s.Q) (long : openN j+1000*(j.s.Q*highN j.s) ≤ N) (no : ∀ h ≤ N, ¬hot j z a h)
    (so : shortN j ≤ openN j) (size : openN j+3000*(j.s.Q*highN j.s) ≤ highN j.s.next)
    (live : ∃ m, openN j ≤ m ∧ m ≤ N ∧ whole j z a m) (sound : ∀ i ≤ N, unhurt j.s j.L j.h z (date a i)) :
    (∃ i, highN j.s ≤ i ∧ i ≤ shortN j ∧ Nineteen.settled j.r j.h z (date a (i+2*highN j.s))) ∨
      ∃ c, date a (4*highN j.s) ≤ c ∧ c ≤ date a N ∧ captures j.r j.h z c := by
  have H := highN_pos j
  have two := two_le j
  have wu : warmup j = 50*highN j.s := rfl
  have hq := Nat.mul_le_mul_right (highN j.s) wide
  have hE : j.s.Q*(266*highN j.s) = 266*(j.s.Q*highN j.s) := by ring
  have eT : turnN j = 34000000000000*j.s.Q := rfl
  have pos := (period_size C.fund K).1
  obtain ⟨mb,b1,b2,b3⟩ := live
  have standing' : ¬bare j z (date a mb) := fun h => h 0 (b3.claims le_rfl (by omega))
  have op : openN j = j.s.Q*(266*highN j.s)+3*highN j.s+warmup j+Window.seekN j+roundN j := rfl
  have sh : shortN j = j.s.Q*(266*highN j.s)+3*highN j.s+warmup j+Window.seekN j+roundM j (turnN j) := rfl
  obtain ⟨E,hE'⟩ : ∃ E, E = j.s.Q*(266*highN j.s) := ⟨_,rfl⟩
  have sk : Window.seekN j = 98000000000*(j.s.Q*highN j.s) := rfl
  have rm : 2819*highN j.s ≤ roundM j (turnN j) := by unfold roundM; omega
  -- the window from one upper dwell on
  obtain ⟨M,hM⟩ : ∃ M, N = highN j.s+(warmup j+M) := ⟨N-highN j.s-warmup j,by omega⟩
  have W : Window j z (a+highN j.s) (warmup j+M) := (C.dry (m := highN j.s) (n := warmup j+M) le_rfl hM.ge fun i _ y => no i (by omega)).window
  have R' : Rowsites j z (a+highN j.s) (warmup j+M) := fun k k0 kQ => by
    have P := (C.part (m := highN j.s) (n := warmup j+M) hM.ge).rowsites
    exact P k k0 kQ
  have A' : armSites j z (a+highN j.s) (warmup j+M) := by
    have := A.shift (r := highN j.s) (by omega)
    rwa [show N-highN j.s = warmup j+M by omega] at this
  have eN : date (a+highN j.s) (warmup j+M) = date a N := by rw [SteadyBirth.date_shift,hM]
  have T : Thaws j z (a+highN j.s) (warmup j+M) := thaws_of (lo := lo) (by rw [eN]; exact dry) (l.trans_le (by
    rw [SteadyBirth.date_shift]; exact date_le.mpr (by omega)))
  -- a long whole stretch, or bare
  obtain ⟨M',hM'⟩ : ∃ M', N = (E+2*highN j.s)+(warmup j+M') := ⟨N-(E+2*highN j.s)-warmup j,by omega⟩
  obtain ⟨q,q1,q2,q3,h⟩ := (C.dry (m := E+2*highN j.s) (n := warmup j+M') (by omega) hM'.ge fun i _ y => no i (by omega)).window.long_or_bare
    wide (S := 2819*highN j.s) (by omega) (by omega)
  rcases h with wh|br
  swap
  · refine (standing' ?_).elim
    obtain ⟨i,rfl⟩ : ∃ r, mb = E+2*highN j.s+r := ⟨mb-(E+2*highN j.s),by omega⟩
    rw [← SteadyBirth.date_shift]
    exact br i (by omega) (by omega)
  have ec : center j.s = ((j.s.Q/2:ℕ):ℤ) := by unfold center; omega
  obtain ⟨w₀,hw⟩ : ∃ w₀, w₀ = E+highN j.s+q := ⟨_,rfl⟩
  have wh' : ∀ i, w₀ ≤ i → i ≤ w₀+2819*highN j.s → whole j z (a+highN j.s) i := fun i x y => by
    obtain ⟨r,rfl⟩ : ∃ r, i = E+highN j.s+r := ⟨i-(E+highN j.s),by omega⟩
    have := wh r (by omega) (by omega)
    rw [show a+(E+2*highN j.s) = a+highN j.s+(E+highN j.s) by ring] at this
    exact whole_shift.mp this
  have back {i : ℕ} (F : Nineteen.settled j.r j.h z (date (a+highN j.s) (i+2*highN j.s))) :
      Nineteen.settled j.r j.h z (date a (highN j.s+i+2*highN j.s)) := by
    rwa [SteadyBirth.date_shift,← add_assoc] at F
  have dead {s : ℕ} (sm : s+highN j.s ≤ mb) (br : ∀ m, s ≤ m → m ≤ warmup j+M → bare j z (date (a+highN j.s) m)) : False := by
    refine standing' ?_
    obtain ⟨i,rfl⟩ : ∃ r, mb = highN j.s+r := ⟨mb-highN j.s,by omega⟩
    rw [← SteadyBirth.date_shift]
    exact br i (by omega) (by omega)
  by_cases near : ∃ k : ℤ, 0 ≤ k ∧ k < j.s.Q ∧ j.s.U ≤ rowAge j z (a+highN j.s) k (w₀+2819*highN j.s)+turnN j
  · obtain ⟨k,k0,kQ,high⟩ := near
    have cf := compute_far C.fund K
    rcases W.round_far T A' (fun x => ext_site (R' _ (exit_span (by omega) x).1 (exit_span (by omega) x).2.1)) wide (w₀ := w₀) (M := turnN j) (by omega) (by omega)
      (by omega) (by omega) (k := k) k0 kQ high wh' (by omega) with ⟨i,i1,i2,y,wi⟩|br
    · exact .inl ⟨highN j.s+i,by omega,by omega,back (W.young_settled T R' (w₀ := i-2819*highN j.s) (i := i) (by omega) (by omega) (by omega)
        (fun i' x x' => wi i' (by omega) x') y (by omega))⟩
    · exact (dead (by omega) br).elim
  push Not at near
  rcases W.round T A' (fun x => ext_site (R' _ (exit_span (by omega) x).1 (exit_span (by omega) x).2.1)) wide (w₀ := w₀) (by omega) wh' (by omega) with ⟨i,i1,i2,y,wi⟩|br
  swap
  · exact (dead (by omega) br).elim
  rcases W.meets_top T (w₀ := w₀) (m := w₀+2819*highN j.s) (i := i) (by omega) le_rfl wh' (by omega)
    (fun k k0 kQ => by have := near k k0 kQ; omega) i1 (by omega) y with y'|⟨n,n1,n2,wn,tn,u1,u2⟩
  · exact .inl ⟨highN j.s+(w₀+2819*highN j.s),by omega,by omega,back (W.young_settled T R' (w₀ := w₀) (by omega) (by omega) le_rfl wh' y' (by omega))⟩
  · obtain ⟨c,c1,c2,cap⟩ := W.turn_seen T R' wide pos (w₀ := w₀) (v₀ := i-2819*highN j.s) (by omega) n1 wn tn u1 u2 n2 (by omega) (by omega)
      (fun i' x x' => wi i' (by omega) x') y (by omega) (by omega) (fun i x => by
        rw [SteadyBirth.date_shift]; exact sound _ (by omega))
    refine .inr ⟨c,le_trans ?_ c1,c2.trans eN.le,cap⟩
    rw [SteadyBirth.date_shift]
    exact date_le.mpr (by omega)

end any

variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {z : ℤ} {a N : ℕ} {lo : Time}

/-- **The row behind an old capture.** The base bids at T, and it was captured last in the first three upper dwells of the strip. Then a
settled low row stands within the short opening. -/
theorem early_row (C : Clean j z a N) (A : armSites j z a N) (dry : j.rimClear z lo (date a N)) (clear : j.clearBand z lo (date a N))
    (l : lo+56000001*j.s.high ≤ date a 0) (K : 4096 ≤ j.s.plan.K) (R : 10000000000000000 ≤ j.s.plan.R) (wide : 160000000000000000 ≤ j.s.Q)
    {T : ℕ} (TN : T ≤ N) {c : Time} (early : c < date a (3*highN j.s)) (sup : ∀ q, c ≤ q → q ≤ date a T → Doom.supportedAt j z q)
    (last : ∀ w, c < w → w ≤ date a T → ¬captures j.r j.h z w) (long : openN j+3000*(j.s.Q*highN j.s) ≤ T) :
    ∃ m, highN j.s ≤ m ∧ m ≤ shortN j+1000*(j.s.Q*highN j.s) ∧ Nineteen.settled j.r j.h z (date a (m+2*highN j.s)) := by
  have H := highN_pos j
  have two := (stages j.s).1
  have HX : 210*highN j.s ≤ j.s.Q*highN j.s := Nat.mul_le_mul_right _ two
  obtain ⟨k1,k2,k3,k4,k5,k6⟩ := bulk C.fund K R wide
  have st := short_time C.fund wide
  have ol := open_least j
  obtain ⟨s,hs⟩ : ∃ s, s = 650*(j.s.Q*highN j.s) := ⟨_,rfl⟩
  have supN : ∀ n, 3*highN j.s ≤ n → n ≤ T → Doom.supportedAt j z (date a n) := fun n n1 n2 =>
    sup _ (early.le.trans (date_le.mpr n1)) (date_le.mpr n2)
  have CT : Clean j z a T := by have := C.part (m := 0) (n := T) (by omega); rwa [Nat.add_zero] at this
  have cold := CT.cold_of (u := 3*highN j.s) supN
  have e (i : ℕ) : date (a+s) i = date a (s+i) := date_shift ..
  have C2 : Clean j z (a+s) (T-s) := CT.part (by omega)
  have A2 : armSites j z (a+s) (T-s) := armSites.shift (z := z) (fun b k kQ => site_trunc (A b k kQ) TN) (by omega)
  have top : date (a+s) (T-s) ≤ date a N := by rw [e]; exact date_le.mpr (by omega)
  have h0 : 0 < j.s.high := by rw [← high_cast]; exact_mod_cast H
  have l1 : lo+j.s.high < date a 0 := by
    refine lt_of_lt_of_le ?_ l
    exact add_lt_add_right (by simpa using (mul_lt_mul_of_pos_right (by norm_num : (1:Time) < 56000001) h0)) lo
  obtain ⟨m,m1,m2,w⟩ := supported_row (supN T (by omega) le_rfl) (by omega)
  rcases C2.short_or_seen A2 (fun x r v l h => dry x r v l (h.trans top)) (l1.trans_le (by rw [e]; exact date_le.mpr (by omega))) K wide (by omega)
    (fun h hN x => cold (s+h) (by omega) (by omega) (by
      unfold hot at x ⊢
      rwa [e] at x)) (by omega) (by omega)
    ⟨m-s,by omega,by omega,by rw [whole_shift,show s+(m-s) = m by omega]; exact w⟩
    (fun i h => (reserve_of_clear clear (l.trans (by rw [e]; exact date_le.mpr (Nat.zero_le _))) ((date_le.mpr h).trans top)).unhurt_before
      (lt_add_of_pos_right _ h0) le_rfl) with ⟨i,i1,i2,low⟩|⟨c',c1,c2,cap⟩
  · refine ⟨s+i,by omega,by omega,?_⟩
    rwa [e,← add_assoc] at low
  · refine (last c' (early.trans_le (le_trans ?_ c1)) (c2.trans ?_) cap).elim
    · rw [e]; exact date_le.mpr (by omega)
    · rw [e]; exact date_le.mpr (by omega)

end
end Gacs.Paper.SteadyBirth
