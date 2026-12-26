module

public import Cont.Highpass

/-! **One period is enough against arms of low age**, whatever stood at the row at the start of the strip. The row is bare or whole soon.
If it is whole with a pitch near the turn, it begins anew soon and comes to the high ages one period later. If not, it climbs to the
high ages within one period. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Stage.Pending Stage.Doom Fifteen Gap15 Control WorkBand WorkBand.Cycle
open scoped Classical ENNReal
noncomputable section

section any
variable {p : Design} {d : ℝ} {j : Stage p d} {z : ℤ} {a N : ℕ} {lo : Time}

/-- The time until a row begins, or climbs. -/
def outsetN (j : Stage p d) : ℕ :=
  j.s.Q*(266*highN j.s)+3*highN j.s+warmup j+Window.seekN j+roundM j (14000000000*j.s.Q)

/-- **Three outcomes for every start**: bare, a beginning, or a long time of high ages only. -/
theorem Clean.outcomes (C : Clean j z a N) (A : armSites j z a N) (dry : j.rimClear z lo (date a N)) (l : lo+j.s.high < date a 0)
    (big : 200000000000000*j.s.Q ≤ j.s.U) (K : 4096 ≤ j.s.plan.K)
    (wide : 160000000000000000 ≤ j.s.Q) (long : outsetN j+climbN j+1000*(j.s.Q*highN j.s)+3*highN j.s ≤ N) (no : ∀ h ≤ N, ¬hot j z a h) :
    (∀ i, outsetN j ≤ i → i ≤ N → bare j z (date a i)) ∨
      (∃ i, highN j.s ≤ i ∧ i ≤ outsetN j ∧ Nineteen.settled j.r j.h z (date a (i+2*highN j.s))) ∨
      ∃ c, c+1000*(j.s.Q*highN j.s) ≤ N ∧ ∀ i, c ≤ i → i ≤ c+1000*(j.s.Q*highN j.s) →
        ∀ k : ℤ, 0 ≤ k → k < j.s.Q → j.s.U ≤ rowAge j z a k i+2000000000*j.s.Q := by
  have H := highN_pos j
  have wu : warmup j = 50*highN j.s := rfl
  have hq := Nat.mul_le_mul_right (highN j.s) wide
  have hE : j.s.Q*(266*highN j.s) = 266*(j.s.Q*highN j.s) := by ring
  unfold outsetN at *
  obtain ⟨E,hE'⟩ : ∃ E, E = j.s.Q*(266*highN j.s) := ⟨_,rfl⟩
  have sk : Window.seekN j = 98000000000*(j.s.Q*highN j.s) := rfl
  have rm : 2819*highN j.s ≤ roundM j (14000000000*j.s.Q) := by unfold roundM; omega
  -- the window from one upper dwell on
  obtain ⟨M,hM⟩ : ∃ M, N = highN j.s+(warmup j+M) := ⟨N-highN j.s-warmup j,by omega⟩
  have W : Window j z (a+highN j.s) (warmup j+M) := (C.dry (m := highN j.s) (n := warmup j+M) le_rfl hM.ge fun i _ y => no i (by omega)).window
  have R := C.rowsites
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
  · refine .inl fun i x y => ?_
    obtain ⟨i,rfl⟩ : ∃ r, i = E+2*highN j.s+r := ⟨i-(E+2*highN j.s),by omega⟩
    rw [← SteadyBirth.date_shift]
    exact br i (by omega) (by omega)
  have two := two_le j
  have ec : center j.s = ((j.s.Q/2:ℕ):ℤ) := by unfold center; omega
  have wh' : ∀ i, E+highN j.s+q ≤ i → i ≤ E+highN j.s+q+2819*highN j.s → whole j z (a+highN j.s) i := fun i x y => by
    obtain ⟨r,rfl⟩ : ∃ r, i = E+highN j.s+r := ⟨i-(E+highN j.s),by omega⟩
    have := wh r (by omega) (by omega)
    rw [show a+(E+2*highN j.s) = a+highN j.s+(E+highN j.s) by ring] at this
    exact whole_shift.mp this
  by_cases all : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z (a+highN j.s) k (E+highN j.s+q+2819*highN j.s)+14000000000*j.s.Q < j.s.U
  · right; right
    obtain ⟨c,_,c2,h⟩ := W.passes_high T A' R' (by omega) (w₀ := E+highN j.s+q) (by omega) big wh' (fun k k0 kQ => by have := all k k0 kQ; omega) (by omega)
    refine ⟨highN j.s+c,by omega,fun i i1 i2 k k0 kQ => ?_⟩
    have := h (i-highN j.s) (by omega) (by omega) k k0 kQ
    unfold rowAge at this ⊢
    rwa [SteadyBirth.date_shift,show highN j.s+(i-highN j.s) = i by omega] at this
  push Not at all
  obtain ⟨k,k0,kQ,high⟩ := all
  have cf := compute_far C.fund K
  rcases W.round_far T A' (fun x => ext_site (R' _ (exit_span (by omega) x).1 (exit_span (by omega) x).2.1)) wide (w₀ := E+highN j.s+q) (M := 14000000000*j.s.Q) (by omega) le_rfl
    (by omega) (by omega) (k := k) k0 kQ high wh' (by omega) with
    ⟨i,i1,i2,y,wi⟩|br
  · right; left
    have F := W.young_settled T R' (w₀ := i-2819*highN j.s) (i := i) (by omega) (by omega) (by omega) (fun i' x x' => wi i' (by omega) x') y (by omega)
    refine ⟨highN j.s+i,by omega,by omega,?_⟩
    rw [SteadyBirth.date_shift,← add_assoc] at F
    exact F
  · refine .inl fun i x y => ?_
    obtain ⟨i,rfl⟩ : ∃ r, i = highN j.s+r := ⟨i-highN j.s,by omega⟩
    rw [← SteadyBirth.date_shift]
    exact br i (by omega) (by omega)

/-- The outset and the climb fit into the short opening and one period. -/
theorem outset_time (wide : 160000000000000000 ≤ j.s.Q) (big : 200000000000000*j.s.Q ≤ j.s.U) :
    outsetN j+climbN j+7000*(j.s.Q*highN j.s) ≤ shortN j+ripeN j ∧ outsetN j+7000*(j.s.Q*highN j.s) ≤ shortN j ∧
      openN j ≤ shortN j+ripeN j := by
  have H := highN_pos j
  have hq := Nat.mul_le_mul_right (highN j.s) wide
  have e1 : (132*(14000000000*j.s.Q+j.s.Q)+737*j.s.Q+2)*highN j.s = 1848000000869*(j.s.Q*highN j.s)+2*highN j.s := by ring
  have e2 : (132*(turnN j+j.s.Q)+737*j.s.Q+2)*highN j.s = 4488000000000869*(j.s.Q*highN j.s)+2*highN j.s := by unfold turnN; ring
  have e3 : climbN j ≤ ripeN j := by
    unfold climbN ripeN
    refine le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.le_add_left _ _)
  have gp : j.s.U ≤ growAt j.s+13200000000*j.s.Q := by
    have : growAt j.s = j.s.U-10200000000*j.s.Q-3000000000*j.s.Q := rfl
    omega
  have t : topN j ≤ (132*(13200000001*j.s.Q)+737*j.s.Q+2)*highN j.s := Nat.mul_le_mul_right _ (by omega)
  have e4 : (132*(13200000001*j.s.Q)+737*j.s.Q+2)*highN j.s = 1742400000869*(j.s.Q*highN j.s)+2*highN j.s := by ring
  have e5 : (132*(j.s.U-1402*j.s.Q)+1550*j.s.Q+1300)*highN j.s ≤ (132*(j.s.U-j.s.Q)+1550*j.s.Q+1300)*highN j.s := Nat.mul_le_mul_right _ (by omega)
  refine ⟨?_,?_,?_⟩
  · unfold outsetN shortN roundM passM topM
    omega
  · unfold outsetN shortN roundM passM topM
    omega
  · unfold openN shortN roundM roundN rollN passN passM topM
    unfold ripeN
    omega

end any

variable (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {z : ℤ} {lo : Time} {a N n k : ℕ} {D : Bool}

/-- **No arm cell below the growth ages stands over the whole strip**, if the strip is one period long. -/
theorem Clean.no_arm_low (C : Clean j z a N) (A : armSites j z a N) (LO : openLoose j) (K : 4096 ≤ j.s.plan.K)
    (wide : 160000000000000000 ≤ j.s.Q) (clear : j.clearBand z lo (date a N)) (l : lo+56000001*j.s.high ≤ date a 0)
    (long : shortN j+ripeN j ≤ N) (kQ : k ≤ j.s.Q)
    (stand : ∀ i ≤ N, Ext.onAt j (endOf j z D) D a k i ∧ Ext.ageAt j (endOf j z D) D a k i ≤ growAt j.s-j.s.Q) : False := by
  have H := highN_pos j
  have two := (stages j.s).1
  have HX : 210*highN j.s ≤ j.s.Q*highN j.s := Nat.mul_le_mul_right _ two
  have h0 : 0 < j.s.high := by rw [← high_cast]; exact_mod_cast H
  have l0 : lo ≤ date a 0 := le_self_add.trans l
  have H1 : lo+j.s.high < date a 0 := by
    refine lt_of_lt_of_le ?_ l
    exact add_lt_add_right (by simpa using (mul_lt_mul_of_pos_right (by norm_num : (1:Time) < 56000001) h0)) lo
  have dry : j.rimClear z lo (date a N) := j.outer_rim clear
  have size := (period_size C.fund K).1
  obtain ⟨t1,t2,_⟩ := outset_time (j := j) wide size
  have root {r n : ℕ} (rn : r+801*(j.s.Q*highN j.s) ≤ n) (nN : n ≤ N) := needs_root (r := r) A kQ rn nN (stand n nN).1 (stand n nN).2
  -- no late conversion
  have no : ∀ h, 2000*(j.s.Q*highN j.s) ≤ h → h ≤ N → ¬hot j z a h := by
    intro h late hN on
    obtain ⟨r,rfl⟩ : ∃ r, h = r+2000*(j.s.Q*highN j.s) := ⟨h-2000*(j.s.Q*highN j.s),by omega⟩
    have P : Clean j z (a+r) (2000*(j.s.Q*highN j.s)) := C.part (by omega)
    have on1 : hot j z (a+r) (2000*(j.s.Q*highN j.s)) := by unfold hot at on ⊢; rwa [date_shift]
    obtain ⟨q,q1,q2,c,_⟩ := root (r := r) (n := r+900*(j.s.Q*highN j.s)) (by omega) (by omega)
    obtain ⟨m,rfl⟩ : ∃ m, q = r+m := ⟨q-r,by omega⟩
    refine P.rowsites.before (m := m) (by unfold reachN; omega) le_rfl on1 (by unfold burst; omega) (endAddr j.s D) ?_
    rw [date_shift]
    exact c
  obtain ⟨r₀,hr₀⟩ : ∃ r₀, r₀ = 2000*(j.s.Q*highN j.s) := ⟨_,rfl⟩
  obtain ⟨N',hN'⟩ : ∃ N', N = r₀+N' := ⟨N-r₀,by omega⟩
  have es (i : ℕ) : date (a+r₀) i = date a (r₀+i) := date_shift ..
  have C2 : Clean j z (a+r₀) N' := C.part (by omega)
  have A2 : armSites j z (a+r₀) N' := by
    have := A.shift (r := r₀) (by omega)
    exact fun b k kQ => site_trunc (this b k kQ) (by omega)
  rcases C2.outcomes A2 (lo := lo) (fun x q v l h => dry x q v l (h.trans (by rw [es]; exact date_le.mpr (by omega))))
      (H1.trans_le (by rw [es]; exact date_le.mpr (by omega))) size K wide (by omega)
      (fun h hN x => no (r₀+h) (by omega) (by omega) (by unfold hot at x ⊢; rwa [es] at x)) with br|⟨m,m3,mN,low⟩|⟨c,cN,high⟩
  · obtain ⟨q,q1,q2,c,_⟩ := root (r := N-900*(j.s.Q*highN j.s)) (n := N) (by omega) (by omega)
    have := br (q-r₀) (by omega) (by omega)
    rw [es,show r₀+(q-r₀) = q by omega] at this
    exact this _ c
  swap
  · obtain ⟨q,q1,q2,c',low⟩ := root (r := r₀+c) (n := r₀+c+900*(j.s.Q*highN j.s)) (by omega) (by omega)
    have sp := claim_range c'
    have := high (q-r₀) (by omega) (by omega) _ sp.1 sp.2
    unfold rowAge at this low
    rw [es,show r₀+(q-r₀) = q by omega] at this
    have ew : growAt j.s = j.s.U-10200000000*j.s.Q-3000000000*j.s.Q := rfl
    omega
  have on := onset_of_settled low
  obtain ⟨m,hm⟩ : ∃ m', m' = r₀+m := ⟨_,rfl⟩
  have on : onset j z a m := by
    obtain ⟨h1,h2⟩ := on
    simp only [es,← Nat.add_assoc,← hm] at h1 h2
    exact ⟨h1,h2⟩
  have hr := Assembly.receiver.room g
  have C1 : Clean j z a (m+ripeN j) := by have := C.part (m := 0) (n := m+ripeN j) (by omega); rwa [Nat.add_zero] at this
  obtain ⟨hi,s,_,paid,top,_⟩ := open_stretch (room_of_width j.s hr) C1 (fun b k kQ => site_trunc (A b k kQ) (by omega)) (by omega) on.1 (LO _ _ on.2)
    (clearBand_mono clear (l0.trans (lead_date g (by omega))) (date_le.mpr (by omega))) le_rfl
  obtain ⟨i',hn⟩ := stretch_date s
  have after : date a m ≤ hi := le_self_add.trans paid
  obtain ⟨i,rfl⟩ : ∃ i, i' = a+i := by
    refine ⟨i'-a,?_⟩
    have : a+m ≤ i' := by rw [hn] at after; unfold date at after; exact_mod_cast after
    omega
  obtain rfl : hi = date a i := hn
  have far : m+2822*highN j.s+1344*(j.s.Q*highN j.s) ≤ i := by
    have : date a (m+(2822+1344*j.s.Q)*highN j.s) ≤ date a i := by
      rw [date_add]
      push_cast
      rw [high_cast]
      have := paid
      unfold lead at this
      push_cast at this
      exact this
    have := date_le.mp this
    have e3 : (2822+1344*j.s.Q)*highN j.s = 2822*highN j.s+1344*(j.s.Q*highN j.s) := by ring
    omega
  have iN := date_le.mp top
  obtain ⟨r,hr⟩ : ∃ r, i = r+850*(j.s.Q*highN j.s) := ⟨i-850*(j.s.Q*highN j.s),by omega⟩
  obtain ⟨q,q1,q2,c,low⟩ := root (r := r) (n := i) (by omega) (by omega)
  have P : Clean j z (a+r) (850*(j.s.Q*highN j.s)) := C.part (by omega)
  obtain ⟨on',_,en⟩ := end_on j.s D
  have rise := stretch_rise s P (by
      rw [date_shift]
      refine le_trans (le_of_eq ?_) (date_le.mpr (show m+2818*highN j.s ≤ r+0 by omega))
      rw [date_add]; push_cast; rw [high_cast]) (by rw [date_shift,← hr]) (by rw [date_shift,← Nat.add_assoc,← hr]; exact date_lt.mpr (Nat.lt_succ_self _))
    on' (u := date a q) (q := date a i) (by rw [date_shift]; exact date_le.mpr q1) (date_le.mpr q2) le_rfl (by
      refine (date_le.mpr (show i ≤ q+growN j*highN j.s from ?_)).trans (le_of_eq ?_)
      · have : growN j*highN j.s = 300000000000*(j.s.Q*highN j.s) := by unfold growN; ring
        omega
      · rw [date_add]; push_cast; rw [high_cast])
  have hi' := Stretch.high s after on'
  have e1 : heightAt j z (endIx j.s D) (date a q) = rowAge j z a (endAddr j.s D) q := by
    change rowAge j z a ((endIx j.s D:ℕ):ℤ) q = _
    rw [en]
  rw [e1] at rise
  have size := (period_size C.fund K).1
  have g' : growR j = 2300000000*j.s.Q := rfl
  have ew : growAt j.s = j.s.U-10200000000*j.s.Q-3000000000*j.s.Q := rfl
  omega

end
end Gacs.Paper.SteadyBirth
