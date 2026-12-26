module

public import Cont.Tidy
public import Cont.Coldrow
public import Cont.Youngband
public import Cont.Latefall

/-! **A claim in the growth ages stands in a paid stretch of its row.** From an onset on the row goes from stretch to stretch. A retired row
is above the last growth age, and between a stretch and its next capture each age is above it too, or it has begun again. Shortly after a
conversion each claim is young (`Clean.new_ages`). -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Stage.Pending Stage.Doom Fifteen Gap15 Control WorkBand WorkBand.Cycle
open scoped Classical ENNReal
noncomputable section

section any
variable {p : Design} {d : ℝ} {j : Stage p d} {z : ℤ} {a n m i r N : ℕ}

/-- The date n lies in a paid stretch from m to i, which begins the row of z at m. -/
def rides (j : Stage p d) (z : ℤ) (a n m i : ℕ) : Prop := highN j.s ≤ m ∧ m ≤ n ∧ n ≤ i ∧ i ≤ m+ripeN j ∧ onset j z a m ∧
  Stretch j z (date a m) (date a i) (j.s.Q/2) ∧ date a m+(lead j.s:Time)*j.s.high ≤ date a i ∧ date a (m+2*highN j.s)+j.s.next.low ≤ date a i

theorem rides.shift (h : rides j z (a+r) n m i) : rides j z a (r+n) (r+m) (r+i) := by
  obtain ⟨h1,h2,h3,h4,⟨h5,h6⟩,h7,h8,h9⟩ := h
  simp only [date_shift,← Nat.add_assoc] at h5 h6 h7 h8 h9
  exact ⟨by omega,by omega,by omega,by omega,⟨h5,h6⟩,h7,h8,h9⟩

/-- **The ages between a stretch and the next capture**: above the last growth age, or begun again. -/
theorem turned (T : Tint j z a N fun _ _ => False) (K : 4096 ≤ j.s.plan.K) (early : highN j.s ≤ i)
    (rows : ∀ q, i ≤ q → q ≤ N → whole j z a q) (near : N ≤ i+2100000000000*(j.s.Q*highN j.s)) {κ : ℤ} (k0 : 0 ≤ κ) (kQ : κ < j.s.Q)
    (step : ∀ q, i ≤ q → q+1 ≤ N → rowAge j z a κ (q+1) = rowAge j z a κ q ∨ rowAge j z a κ (q+1) = rowAge j z a κ q+1 ∨
      (rowAge j z a κ (q+1) = 0 ∧ rowAge j z a κ q+1 = j.s.U))
    (top : j.s.U < rowAge j z a κ i+3*j.s.Q) :
    ∀ q, i ≤ q → q ≤ N → j.s.U < rowAge j z a κ q+3*j.s.Q ∨ rowAge j z a κ q ≤ 20000000000000*j.s.Q := by
  have size := (period_size T.fund K).1
  have two := (stages j.s).1
  have sw : stopAt j.s = j.s.U-10200000000*j.s.Q := rfl
  intro q
  induction q with
  | zero => exact fun x _ => by obtain rfl : i = 0 := by omega
                                exact .inl top
  | succ q ih =>
    intro iq qN
    rcases Nat.lt_or_ge q i with x|x
    · obtain rfl : i = q+1 := by omega
      exact .inl top
    have now := ih x (by omega)
    have st := step q x qN
    rcases now with hi|lo
    · omega
    by_contra! bad
    have at' : rowAge j z a κ (q+1) = 20000000000000*j.s.Q+1 := by omega
    obtain ⟨t,w,ht,e⟩ := T.age_drift (m := i) (n := q+1) (k := κ) (by omega) iq qN fun q' x y => (rows q' x (by omega)).claims k0 kQ
    have lc := lag_count j (n := q+1-i) (q := 2100000000000*j.s.Q) (by
      have : 2100000000000*j.s.Q*highN j.s = 2100000000000*(j.s.Q*highN j.s) := by ring
      omega)
    have ht' := abs_le.mp ht
    have lim : rowAge j z a κ i < j.s.U := (j.A.F (j.A.h (pt j z κ) (date a i))).age.isLt
    rw [at'] at e
    rcases le_or_gt 0 w with w0|w0
    · have : (0:ℤ) ≤ w*j.s.U := by positivity
      omega
    · have : w*(j.s.U:ℤ) ≤ -1*j.s.U := mul_le_mul_of_nonneg_right (by omega) (by positivity)
      omega

end any

variable (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {z : ℤ} {lo : Time} {a N n : ℕ}

/-- **At the end of a stretch each age is among the last 2Q.** -/
theorem _root_.Gacs.Paper.SteadyBirth.Stretch.high {p : Design} {d : ℝ} {j : Stage p d} {z : ℤ} {lo hi : Time} (b : Stretch j z lo hi (j.s.Q/2))
    (lh : lo ≤ hi) {k : ℕ} (kQ : k < j.s.Q) : j.s.U < heightAt j z k hi+3*j.s.Q := by
  have size := (stages j.s).1
  have pv : j.s.Q/2 < j.s.Q := by omega
  have dist := pitch_distance (s:=j.s) (n:=j.s.Q) (b.strip.rows hi ⟨lh,le_rfl⟩).2.1 kQ (j.s.Q/2) pv (by omega) (by omega)
  have late : ¬j.belowAt z (j.s.Q/2) hi := b.late
  unfold belowAt at late
  change (stateRow j.r j.h z hi (j.s.Q/2)).age.val ≤ (stateRow j.r j.h z hi k).age.val+j.s.Q at dist
  change j.s.U < (stateRow j.r j.h z hi k).age.val+3*j.s.Q
  omega

/-- A row up to its capture is not frozen. -/
theorem clip_thawed {b cap w : Time} (cs : Caller.Clip j z lo b cap (j.s.Q/2)) {n : ℕ} (on : n < j.s.Q) (h1 : b ≤ w) (h2 : w ≤ cap) :
    (j.cell (j.h (Nineteen.place j.s z n) w)).2.core.val.frozen.val = 0 := by
  have pos : 0 < j.s.high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have deep : lo+2817*j.s.high < w := by
    refine lt_of_lt_of_le ?_ (cs.margin.trans h1)
    apply add_lt_add_right
    apply mul_lt_mul_of_pos_right _ pos
    exact_mod_cast (show 2817 < lead j.s by unfold lead;omega)
  refine j.thawed_rim cs.dry cs.safe ?_ deep h2 (j.rim_self on) (j.cohort_resident (cs.alive w ⟨h1,h2⟩).1 on)
  intro t ht
  rcases le_total t b with l|l
  · exact (cs.start.rows _ ⟨ht.1,l⟩).cohort
  exact (cs.alive t ⟨l,ht.2⟩).1

/-- **From an onset on, a claim in the growth ages stands in a stretch.** -/
theorem ride_on (C : Clean j z a N) (A : armSites j z a N) (LO : openLoose j) (K : 4096 ≤ j.s.plan.K) (wide : 160000000000000000 ≤ j.s.Q)
    (clear : j.clearBand z lo (splitEnd j.s (date a N))) (l : lo+56000001*j.s.high ≤ date a 0) (room : n+earlyN j ≤ N) (k : ℕ) :
    ∀ m, n < m+k → m ≤ n → highN j.s ≤ m → onset j z a m → (∀ h, m < h → h ≤ n → ¬hot j z a h) →
      ∀ {κ : ℤ}, claim j z κ (date a n) → growAt j.s < rowAge j z a κ n → rowAge j z a κ n+3*j.s.Q ≤ j.s.U → ∃ m i, rides j z a n m i ∧ i ≤ N := by
  have l0 : lo ≤ date a 0 := le_self_add.trans l
  have H := highN_pos j
  have two := (stages j.s).1
  have hr := Assembly.receiver.room g
  have size := (period_size C.fund K).1
  have sw : stopAt j.s = j.s.U-10200000000*j.s.Q := rfl
  have ew : growAt j.s = stopAt j.s-3000000000*j.s.Q := rfl
  induction k with
  | zero => intro m mk mn; omega
  | succ k ih =>
    intro m mk mn m3 on no κ c g1 g2
    have clear1 : j.clearBand z (date a m) (splitEnd j.s (date a N)) := clearBand_mono clear (l0.trans (date_le.mpr (Nat.zero_le _))) le_rfl
    have ex : earlyN j = (132*13200000001+2000)*(j.s.Q*highN j.s) := rfl
    have HX : 210*highN j.s ≤ j.s.Q*highN j.s := Nat.mul_le_mul_right _ two
    rcases open_or (room_of_width j.s hr) C A m3 on.1 (LO _ _ on.2)
      (clearBand_mono clear (l0.trans (lead_date g m3)) (FinishSpan.end_later j.s (date a N))) (by omega) with ⟨hi,s,_,paid,top',top,up⟩|⟨_,s⟩
    swap
    · exfalso
      obtain ⟨κ0,κQ⟩ := claim_span c
      obtain ⟨κ',rfl⟩ := Int.eq_ofNat_of_zero_le κ0
      have := cold_not_soon s (room_of_width j.s hr) (LO _ _ on.2) C A K mn room (i := κ') (by omega)
      omega
    obtain ⟨i',hn⟩ := stretch_date s
    have after : date a m ≤ hi := le_self_add.trans paid
    obtain ⟨i,rfl⟩ : ∃ i, i' = a+i := by
      refine ⟨i'-a,?_⟩
      have : a+m ≤ i' := by rw [hn] at after; unfold date at after; exact_mod_cast after
      omega
    obtain rfl : hi = date a i := hn
    have mi : m ≤ i := date_le.mp after
    have iN' : i ≤ N := date_le.mp top'
    have far : m+2822*highN j.s ≤ i := by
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
    have rows : ∀ i₁, m ≤ i₁ → i₁ ≤ i → whole j z a i₁ := fun i₁ l u =>
      whole_of_cohort (s.strip.rows _ ⟨date_le.mpr l,date_le.mpr u⟩).cohort
    rcases Nat.le_total n i with ni|ni
    · exact ⟨m,i,⟨m3,mn,ni,date_le.mp top,on,s,paid,up⟩,iN'⟩
    obtain ⟨κ0,κQ⟩ := claim_span c
    have e (i₁ : ℕ) : date (a+(m+highN j.s)) i₁ = date a (m+highN j.s+i₁) := date_shift ..
    have W : Window j z (a+(m+highN j.s)) (n-(m+highN j.s)) := by
      have D := C.dry (m := m+highN j.s) (n := n-(m+highN j.s)) (by omega) (by omega) (fun i₁ l u => by
        rcases Nat.le_total i₁ i with c|c
        · exact whole_cold (rows i₁ (by omega) c)
        · exact no i₁ (by omega) (by omega))
      exact D.window
    rcases retire_or_keep j s with gone|kept
    · -- the row stands under the order from i on
      exfalso
      obtain ⟨q,hq⟩ : ∃ q, i = m+highN j.s+(q+1) := ⟨i-m-highN j.s-1,by omega⟩
      have base := fresh_of_stretch (a := a+(m+highN j.s)) (m := q) s paid gone (by rw [e,hq])
      have rim := s.strip.dry
      have band : j.clearBand z (date a m) (date a n) :=
        clearBand_mono clear1 le_rfl ((date_le.mpr (by omega)).trans (FinishSpan.end_later j.s (date a N)))
      have thaw : Thaw j z (a+(m+highN j.s)) (43*highN j.s) (q+1) (n-(m+highN j.s)) := by
        refine band_thaw (lo := date a m) ?_ ?_ (fun t ht => ?_) ?_
        · rw [e,show m+highN j.s+(n-(m+highN j.s)) = n by omega]
          exact j.outer_rim band
        · rw [e,show m+highN j.s+(n-(m+highN j.s)) = n by omega]
          exact fun k kQ w hw => (untilEnd s band) k kQ w hw
        · rw [e] at ht
          exact (s.strip.rows t ⟨ht.1,ht.2.trans (date_le.mpr (by omega))⟩).cohort
        · rw [e,← hq,← high_cast]
          have : date a m+2817*(highN j.s:Time) = date a (m+2817*highN j.s) := by rw [date_add]; push_cast; rfl
          rw [this]
          exact date_lt.mpr (by omega)
      have pre : ∀ i₁, 43*highN j.s ≤ i₁ → i₁ ≤ q+1 → whole j z (a+(m+highN j.s)) i₁ := fun i₁ _ u =>
        whole_shift.mpr (rows _ (by omega) (by omega))
      have x := W.ordered (by omega) base (by omega) le_rfl (by omega) pre thaw (n-(m+highN j.s)) (by omega) le_rfl κ
        (by rw [e,show m+highN j.s+(n-(m+highN j.s)) = n by omega]; exact c)
      rw [e,show m+highN j.s+(n-(m+highN j.s)) = n by omega] at x
      have := x.1.2.2
      change j.s.U-2*j.s.Q < rowAge j z a κ n at this
      omega
    -- the row is captured again
    have iN : splitEnd j.s (date a i) ≤ splitEnd j.s (date a N) := splitEnd_mono j.s (date_le.mpr (by omega))
    have band : j.clearBand z (date a m) (splitEnd j.s (date a i)) := clearBand_mono clear1 le_rfl iN
    obtain ⟨v,v1,v2,cap⟩ := postCut s hr paid band kept
    have band' : j.clearBand z (date a m) v := clearBand_mono band le_rfl v2
    have clip : Caller.Clip j z (date a m) (date a i) v (j.s.Q/2) :=
      ⟨hr,s.strip,paid,s.late,kept,v1.le,.inl v2,j.outer_rim band',untilEnd s band'⟩
    rcases le_or_gt (date a n) v with nv|nv
    · exfalso
      have full (q : ℕ) (x : i ≤ q) (y : q ≤ n) : whole j z a q :=
        whole_of_cohort (clip.alive _ ⟨date_le.mpr x,(date_le.mpr y).trans nv⟩).1
      obtain ⟨k',rfl⟩ := Int.eq_ofNat_of_zero_le κ0
      have k'Q : k' < j.s.Q := by omega
      have tl : tailN j ≤ 2000000000001*(j.s.Q*highN j.s) := by
        have : tailN j = 2000000000000*(j.s.Q*highN j.s)+1000000000008*highN j.s := by unfold tailN splitSpan; ring
        have := Nat.mul_le_mul_right (highN j.s) wide
        omega
      have ne : n ≤ i+tailN j := by
        have := nv.trans v2
        rw [splitEnd_date] at this
        exact date_le.mp this
      have T := (show Clean j z a n by have := C.part (m := 0) (n := n) (by omega); rwa [Nat.add_zero] at this).loose
      have key := turned T K (i := i) (by omega) full (by omega) κ0 κQ (fun q x y => by
        have w := W.age_walk (k := (k':ℤ)) (n := q-(m+highN j.s)) (by omega) (by omega) κ0 κQ
          (by rw [e,show m+highN j.s+(q-(m+highN j.s)) = q by omega]; exact (full q x (by omega)).claims κ0 κQ)
          (by rw [e,show m+highN j.s+(q-(m+highN j.s)+1) = q+1 by omega]; exact (full (q+1) (by omega) y).claims κ0 κQ)
          (by rw [e,show m+highN j.s+(q-(m+highN j.s)) = q by omega]
              exact clip_thawed g clip k'Q (date_le.mpr x) ((date_le.mpr (by omega)).trans nv))
        have s1 : rowAge j z (a+(m+highN j.s)) (k':ℤ) (q-(m+highN j.s)) = rowAge j z a k' q := by
          unfold rowAge; rw [e,show m+highN j.s+(q-(m+highN j.s)) = q by omega]
        have s2 : rowAge j z (a+(m+highN j.s)) (k':ℤ) (q-(m+highN j.s)+1) = rowAge j z a k' (q+1) := by
          unfold rowAge; rw [e,show m+highN j.s+(q-(m+highN j.s)+1) = q+1 by omega]
        rwa [s1,s2] at w) (Stretch.high s after k'Q) n ni le_rfl
      omega
    obtain ⟨r,hr'⟩ := grid_candidate j.r j.h z j.gridline cap.1
    obtain ⟨m',rfl⟩ : ∃ m', r = a+(m'+2*highN j.s) := by
      refine ⟨r-a-2*highN j.s,?_⟩
      rw [hr'] at v1
      unfold date at v1
      have : a+i < r := by exact_mod_cast v1
      omega
    obtain rfl : v = date a (m'+2*highN j.s) := hr'
    have m1 : i < m'+2*highN j.s := date_lt.mp v1
    have m2 : m'+2*highN j.s < n := date_lt.mp nv
    exact ih m' (by omega) (by omega) (by omega) (onset_of_settled cap.2.1) (fun h x y => no h (by omega) y) c g1 g2

/-- **A claim in the growth ages stands in a paid stretch.** -/
theorem Clean.ride (C : Clean j z a N) (A : armSites j z a N) (K : 4096 ≤ j.s.plan.K) (R : 10000000000000000 ≤ j.s.plan.R) (LO : openLoose j) (wide : 160000000000000000 ≤ j.s.Q)
    (clear : j.clearBand z lo (splitEnd j.s (date a N))) (l : lo+56000001*j.s.high ≤ date a 0)
    (long : convN j+shortN j+4*highN j.s ≤ n) (long' : openN j+5002*(j.s.Q*highN j.s) ≤ n ∨ ∀ i ≤ 3*highN j.s, bare j z (date a i))
    (room : n+earlyN j ≤ N)
    {κ : ℤ} (c : claim j z κ (date a n)) (g1 : growAt j.s < rowAge j z a κ n) (g2 : rowAge j z a κ n+3*j.s.Q ≤ j.s.U) : ∃ m i, rides j z a n m i ∧ i ≤ N := by
  have H := highN_pos j
  have two := (stages j.s).1
  have HX : 210*highN j.s ≤ j.s.Q*highN j.s := Nat.mul_le_mul_right _ two
  have h0 : 0 < j.s.high := by rw [← high_cast]; exact_mod_cast H
  have H1 : lo+j.s.high < date a 0 := by
    refine lt_of_lt_of_le ?_ l
    exact add_lt_add_right (by simpa using (mul_lt_mul_of_pos_right (by norm_num : (1:Time) < 56000001) h0)) lo
  have dry : j.rimClear z lo (date a N) := j.outer_rim (clearBand_mono clear le_rfl (FinishSpan.end_later j.s (date a N)))
  have Cn : Clean j z a n := by have := C.part (m := 0) (n := n) (by omega); rwa [Nat.add_zero] at this
  have An : armSites j z a n := fun b k kQ => site_trunc (A b k kQ) (by omega)
  rcases last_hot g (j := j) (z := z) (a := a) n with no|⟨h,hn,on,no⟩
  · rcases long' with long'|none
    · rcases Cn.opening An (fun x r v l h => dry x r v l (h.trans (date_le.mpr (by omega)))) H1 wide (by omega) no with br|⟨i,i1,i2,low⟩
      · exact (br n (by omega) le_rfl κ c).elim
      · exact ride_on g C A LO K wide clear l room (n+1) i (by omega) (by omega) i1 (onset_of_settled low) (fun h _ => no h) c g1 g2
    · exact ((Cn.rowsites.bare_ripe (fun i iN k k0 kQ rp => no i iN ⟨k,k0,kQ,rp.1,rp.2.1⟩) (fun i iH => none i (by omega)) n le_rfl) κ c).elim
  rcases Nat.le_total n (h+shortN j+4*highN j.s) with close|far
  · have five : 5000*(j.s.Q*highN j.s) ≤ h := by unfold convN bareN spanN at long; omega
    have st := short_time C.fund wide
    have sw : stopAt j.s = j.s.U-10200000000*j.s.Q := rfl
    have ew : growAt j.s = stopAt j.s-3000000000*j.s.Q := rfl
    have us := period_long C.fund K
    have RQ := Nat.mul_le_mul_right j.s.Q R
    rcases C.new_ages K R wide on five hn (by omega) (by omega) c with x|x <;> omega
  · -- the last conversion is far before n
    obtain ⟨n',hn'⟩ : ∃ n', n = h+1+n' := ⟨n-(h+1),by omega⟩
    obtain ⟨N',hN'⟩ : ∃ N', N = h+1+N' := ⟨N-(h+1),by omega⟩
    have e (i : ℕ) : date (a+(h+1)) i = date a (h+1+i) := date_shift ..
    have C2 : Clean j z (a+(h+1)) N' := C.part (by omega)
    have C3 : Clean j z (a+(h+1)) n' := C.part (by omega)
    have A2 : armSites j z (a+(h+1)) N' := by
      have := A.shift (r := h+1) (by omega)
      exact fun b k kQ => site_trunc (this b k kQ) (by omega)
    have A3 : armSites j z (a+(h+1)) n' := fun b k kQ => site_trunc (A2 b k kQ) (by omega)
    have no' : ∀ i ≤ n', ¬hot j z (a+(h+1)) i := fun i iN x => no (h+1+i) (by omega) (by omega) (by
      unfold hot at x ⊢
      rwa [e] at x)
    have cl' : j.clearBand z lo (splitEnd j.s (date (a+(h+1)) N')) := by rw [e,← hN']; exact clear
    have l' : lo+56000001*j.s.high ≤ date (a+(h+1)) 0 := by rw [e]; exact l.trans (date_le.mpr (by omega))
    have H2 : lo+j.s.high < date (a+(h+1)) 0 := by rw [e]; exact H1.trans_le (date_le.mpr (by omega))
    have dry' : j.rimClear z lo (date (a+(h+1)) n') := fun x r v l h => dry x r v l (h.trans (by rw [e]; exact date_le.mpr (by omega)))
    have back : (∃ m i, rides j z (a+(h+1)) n' m i ∧ i ≤ N') → ∃ m i, rides j z a n m i ∧ i ≤ N := fun ⟨m,i,x,y⟩ => ⟨h+1+m,h+1+i,by rw [hn']; exact x.shift,by omega⟩
    have en : rowAge j z (a+(h+1)) κ n' = rowAge j z a κ n := by unfold rowAge; rw [e,← hn']
    have c' : claim j z κ (date (a+(h+1)) n') := by rw [e,← hn']; exact c
    rw [← en] at g1 g2
    have finish (start : ∀ k, claim j z k (date (a+(h+1)) (2*highN j.s)) →
        nearly j.s.U (33000000000000*j.s.Q) (rowAge j z (a+(h+1)) k (2*highN j.s)) 0) : ∃ m i, rides j z a n m i ∧ i ≤ N := by
      refine back ?_
      rcases C3.opening_short A3 dry' H2 K wide (by omega) no' start with br|⟨i,i1,i2,low⟩|⟨i,i1,i2,wh,age⟩
      · exact (br n' (by omega) le_rfl κ c').elim
      · exact ride_on g C2 A2 LO K wide cl' l' (by omega) (n'+1) i (by omega) (by omega) i1 (onset_of_settled low) (fun h _ => no' h) c' g1 g2
      · exact ride_on g C2 A2 LO K wide cl' l' (by omega) (n'+1) i (by omega) (by omega) i1 (onset_of_whole wh age) (fun h _ => no' h) c' g1 g2
    -- if the base is bare at a date shortly before, every claim is young
    have young {s r : ℕ} (sr : h+1+2*highN j.s = r+s) (none : bare j z (date a r)) (near : s ≤ 5005*(j.s.Q*highN j.s))
        {r₀ : ℕ} (rr : r = r₀+2*highN j.s) : ∀ k, claim j z k (date (a+(h+1)) (2*highN j.s)) →
        nearly j.s.U (33000000000000*j.s.Q) (rowAge j z (a+(h+1)) k (2*highN j.s)) 0 := fun k c => by
      have er (i : ℕ) : date (a+r₀) i = date a (r₀+i) := date_shift ..
      have P : Clean j z (a+r₀) (2*highN j.s+s) := C.part (by omega)
      have ix : r₀+(2*highN j.s+s) = h+1+2*highN j.s := by omega
      have c' : claim j z k (date (a+r₀) (2*highN j.s+s)) := by rw [er,ix,← e]; exact c
      obtain ⟨x,hx,nx⟩ := P.loose.age_from (s := 2*highN j.s) le_rfl _ (by omega) le_rfl k c'
      rcases hx with rfl|⟨k',on',_⟩
      · have same : rowAge j z (a+r₀) k (2*highN j.s+s) = rowAge j z (a+(h+1)) k (2*highN j.s) := by
          unfold rowAge
          rw [er,e,ix]
        rw [same] at nx
        refine nx.mono ?_
        unfold driftN
        have := lag_count j (n := 2*highN j.s+s-2*highN j.s) (q := 5005*j.s.Q) (by
          have : 5005*j.s.Q*highN j.s = 5005*(j.s.Q*highN j.s) := by ring
          omega)
        omega
      · rw [er,← rr] at on'
        exact (none k' on').elim
    rcases Nat.lt_or_ge h (5000*(j.s.Q*highN j.s)) with early|later
    · rcases long' with long'|none
      · refine back ?_
        rcases C3.opening A3 dry' H2 wide (by omega) no' with br|⟨i,i1,i2,low⟩
        · exact (br n' (by omega) le_rfl κ c').elim
        · exact ride_on g C2 A2 LO K wide cl' l' (by omega) (n'+1) i (by omega) (by omega) i1 (onset_of_settled low) (fun h _ => no' h) c' g1 g2
      · exact finish (young (s := h+1) (r := 2*highN j.s) (r₀ := 0) (by omega) (none _ (by omega)) (by omega) (by omega))
    obtain ⟨r,hr⟩ : ∃ r, h = r+4000*(j.s.Q*highN j.s) := ⟨h-4000*(j.s.Q*highN j.s),by omega⟩
    have er (i : ℕ) : date (a+r) i = date a (r+i) := date_shift ..
    have P : Clean j z (a+r) (4000*(j.s.Q*highN j.s)) := C.part (by omega)
    have on1 : hot j z (a+r) (4000*(j.s.Q*highN j.s)) := by
      unfold hot at on ⊢
      rwa [er,← hr]
    have none := P.rowsites.before (m := 3000*(j.s.Q*highN j.s)) (by unfold reachN; omega) le_rfl on1 (by unfold burst; omega)
    rw [er] at none
    exact finish (young (s := 1000*(j.s.Q*highN j.s)+1+2*highN j.s) (r := r+3000*(j.s.Q*highN j.s))
      (r₀ := r+3000*(j.s.Q*highN j.s)-2*highN j.s) (by omega) none (by omega) (by omega))

end
end Gacs.Paper.SteadyBirth
