module

public import Cont.Rivalhush
public import Cont.Nearroot

/-! **The rival one body beyond the target, on dry ground.** A cell y with x-3B < y ≤ x-2B which asks for growth to the right is the pitch
next to the last of the arm of a flagged full row w, x-2B'-B < w ≤ x-2B' (`Wideland.outer_ask`). `Rivalsite.hush` applies to w: some time after
the ask, for 120X dates, the last pitch hides y or y has left its growth ages (`Wideland.hushed`).

WARNING, as in `Leftland`: `L : Law j.s j.M` contains the candidate rules R1-R3. This says nothing about the present machine. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control Kept132
open Gacs.Paper.Frontier.Stage.Pending Gacs.Paper.Frontier.Stage.Ballot Gacs.Paper.Frontier.WorkBand Gacs.Paper.Frontier.WorkBand.Cycle
open scoped Classical ENNReal
noncomputable section

/-- The base of an arm cell to the left. -/
theorem arm_base_left {p : Design} {d : ℝ} {j : Stage p d} {y : ℤ} {a n : ℕ} (w : Ext.wing j y false (date a n)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ j.s.Q ∧ Ext.spot j (endOf j (y+(k:ℤ)*j.s.B) false) false (k:ℤ) = y ∧
      Ext.onAt j (endOf j (y+(k:ℤ)*j.s.B) false) false a k n := by
  obtain ⟨h1,h2⟩ := Ext.wing_far w
  obtain ⟨k,hk⟩ : ∃ k : ℕ, (k:ℤ) = away j.s false (j.data y (date a n)).repair.addr.val := ⟨_,Int.toNat_of_nonneg (by omega)⟩
  have sp : Ext.spot j (endOf j (y+(k:ℤ)*j.s.B) false) false (k:ℤ) = y := by
    show pt j (pt j (y+(k:ℤ)*j.s.B) 0) (-1*(k:ℤ)) = y
    unfold pt; ring
  exact ⟨k,by omega,by omega,sp,by rw [sp]; exact w,by rw [sp]; exact hk.symm⟩

theorem full_shift {p : Design} {d : ℝ} {j : Stage p d} {z : ℤ} {a r n : ℕ} (F : fullFor j z a (r+n)) : fullFor j z (a+r) n := by
  obtain ⟨D,h⟩ := F
  exact ⟨D,fun m m1 m2 l l0 lQ => by rw [date_shift]; exact h (r+m) (by omega) (by omega) l l0 lQ⟩

variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {x z o w y : ℤ} {A lo : Time} {a N T r₀ F E : ℕ}

/-- **No arm cell to the left over the body left of the target.** -/
theorem Wideland.no_left (S : Wideland j x A lo a N T r₀ F E)
    (y0 : x-2*j.s.B ≤ y) (y1 : y < x) {n : ℕ} (low : F+rivalN j ≤ n)
    (high : n+earlyN j+7000000001000*(j.s.Q*highN j.s) ≤ E) : (j.data y (date a n)).kind ≠ .growth false := fun gr => by
  have B := wide_body j
  have two := (stages j.s).1
  obtain ⟨s1,s2,s3,s4,s5,s6,s7,s8,s9⟩ := S.sizes
  have ro := S.room
  have wu : warmup j = 50*highN j.s := rfl
  have fl : fallN j = endN j+3*highN j.s+Window.seekN j := rfl
  have od := S.order
  have lg := S.long
  have ti : tidyN j r₀ = r₀+(bareN j+1000*(j.s.Q*highN j.s))+shortN j+3000*(j.s.Q*highN j.s) := rfl
  have fr : rivalN j = bareN j+earlyN j+4000*(j.s.Q*highN j.s) := rfl
  have cv : convN j = bareN j+1000*(j.s.Q*highN j.s) := rfl
  obtain ⟨k,k1,kQ,sp,on⟩ := arm_base_left (j := j) (y := y) (a := a) (n := n) (.inr gr)
  have h1 : (1:ℤ)*j.s.B ≤ (k:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast k1) B.1.le
  have h2 : (k:ℤ)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast kQ) B.1.le
  obtain ⟨z,hz⟩ : ∃ z, z = y+(k:ℤ)*j.s.B := ⟨_,rfl⟩
  rw [← hz] at sp on
  have z0 : x-j.s.B ≤ z := by linarith
  have z1 : z < x+(j.s.next.B:ℤ) := by linarith [B.2.2]
  obtain ⟨q,m,i,nq,qn,c⟩ := (S.D.clean (z := z) (by linarith [B.1]) (by linarith [B.1])).rival_arm g (S.D.arms (by linarith [B.1]) (by linarith [B.1])) S.K S.R S.LO S.wide
    (S.D.band (by linarith [B.1]) (by linarith [B.1])) (le_trans (by gcongr; norm_num) S.D.start) (n := n) (by omega) (by omega) on (by rw [sp]; exact gr)
  obtain ⟨⟨_,mq,qi,_,_,b,_⟩,iq,_⟩ := c
  have near : |z-x| < (j.s.next.B:ℤ) := by rw [abs_lt]; constructor <;> linarith [B.1]
  have br := S.empty z near i (by omega) (by omega)
  have wh := whole_of_cohort (b.strip.rows (date a i) ⟨date_le.mpr (by omega),le_rfl⟩).cohort
  exact br 0 ((whole.upright wh) 0 le_rfl (by omega))

/-- **A cell two pitches beyond the target which asks for growth to the right** is the pitch next to the last of the arm of a sender. -/
theorem Wideland.outer_ask (S : Wideland j x A lo a N T r₀ F E) (L : Law j.s j.M) (cell : L.cell = j.cell)
    (bids : ∀ t, A ≤ t → t ≤ A+2*j.s.next.high → bidsAt j (x+(j.s.next.B:ℤ)) true t)
    (un : ∀ z, |z-x| < (j.s.next.B:ℤ) → ∀ t, A ≤ t → t ≤ A+2*j.s.next.high → ¬standing j.r j.h z t)
    (y0 : x-3*j.s.B < y) (y1 : y ≤ x-2*j.s.B) {n : ℕ} (low : F+rivalN j ≤ n)
    (high : n+earlyN j+7000000001000*(j.s.Q*highN j.s) ≤ E) (ask : growingTo (j.readControl y (date a n)) true) :
    (j.data y (date a n)).kind = .growth true ∧ (j.data y (date a n)).core.val.age.val ≤ stopAt j.s ∧
      ∃ m i, casts j (y-2*(j.s.next.B:ℤ)+2*j.s.B) a true n m i ∧ n+1100000000000*(j.s.Q*highN j.s) ≤ i := by
  have B := wide_body j
  have two := (stages j.s).1
  obtain ⟨s1,s2,s3,s4,s5,s6,s7,s8,s9⟩ := S.sizes
  have ro := S.room
  have fl : fallN j = endN j+3*highN j.s+Window.seekN j := rfl
  have od := S.order
  have lg := S.long
  have ti : tidyN j r₀ = r₀+(bareN j+1000*(j.s.Q*highN j.s))+shortN j+3000*(j.s.Q*highN j.s) := rfl
  have fr : rivalN j = bareN j+earlyN j+4000*(j.s.Q*highN j.s) := rfl
  have cv : convN j = bareN j+1000*(j.s.Q*highN j.s) := rfl
  have h0 : 0 < j.s.high := by rw [← high_cast]; exact_mod_cast s2
  obtain ⟨g1,g2,g3,_,g4,_⟩ := ask
  rcases g4 with ⟨ext,ne,_⟩|⟨ad,mem⟩
  · obtain ⟨k,k1,kQ,ad,sp,on⟩ := arm_base (j := j) (y := y) (a := a) (n := n) ext
    have kl : k ≠ j.s.Q := by
      rintro rfl
      refine ne ?_
      unfold endCell index
      change ((j.data y (date a n)).repair.addr.val:ℤ)%(j.s.Q:ℤ) = (j.s.Q:ℤ)-1
      rw [ad,show (j.s.Q:ℤ)-1+j.s.Q = (j.s.Q:ℤ)-1+j.s.Q*1 by ring,Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have h1 : (1:ℤ)*j.s.B ≤ (k:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast k1) B.1.le
    have h2 : (k:ℤ)*j.s.B ≤ ((j.s.Q:ℤ)-1)*j.s.B := mul_le_mul_of_nonneg_right (by omega) B.1.le
    have e' : ((j.s.Q:ℤ)-1)*j.s.B = (j.s.Q:ℤ)*j.s.B-j.s.B := by ring
    obtain ⟨w,hw⟩ : ∃ w, w = y-((j.s.Q:ℤ)-1+k)*j.s.B := ⟨_,rfl⟩
    rw [← hw] at sp on
    have hw' : w = y-(j.s.next.B:ℤ)+j.s.B-(k:ℤ)*j.s.B := by rw [hw,B.2.2]; ring
    have w0 : x-2*(j.s.next.B:ℤ) < w+j.s.B := by rw [hw',B.2.2]; linarith [B.1]
    have w1 : w < x+(j.s.next.B:ℤ) := by rw [hw']; linarith [B.1,B.2.1]
    have gr := (S.D.clean (z := w) (by linarith [B.1]) (by linarith [B.1])).channels (D := true) (S.D.arms (by linarith) (by linarith [B.1]))
      (S.D.rim (by linarith) (by linarith [B.1])) (lt_of_lt_of_le (by gcongr; exact lt_mul_of_one_lt_left h0 (by norm_num)) S.D.start) S.K S.wide (n := n) (by omega) (by omega) on (by
        unfold Ext.ageAt
        rw [sp]
        exact (Nat.sub_le _ _).trans_lt g1)
    rcases Nat.lt_or_ge k (j.s.Q-1) with c|c
    · exfalso
      have h3 : (k:ℤ)*j.s.B ≤ ((j.s.Q:ℤ)-2)*j.s.B := mul_le_mul_of_nonneg_right (by omega) B.1.le
      have e3 : ((j.s.Q:ℤ)-2)*j.s.B = (j.s.Q:ℤ)*j.s.B-2*j.s.B := by ring
      exact S.no_growth L cell bids un (by rw [hw',B.2.2]; linarith [B.1]) w1 low high on gr
    obtain rfl : k = j.s.Q-1 := by omega
    have ew : y-2*(j.s.next.B:ℤ)+2*j.s.B = w := by rw [hw',B.2.2]; push_cast [Nat.cast_sub (show 1 ≤ j.s.Q by omega)]; ring
    rw [ew]
    refine ⟨by rw [sp] at gr; exact gr,g2,?_⟩
    exact (S.D.clean (z := w) (by linarith [B.1]) (by linarith [B.1])).rival_near g (S.D.arms (by linarith) (by linarith [B.1])) S.K S.R S.LO S.wide
      (S.D.band_wide (by linarith) (by linarith [B.1])) (le_trans (by gcongr; norm_num) S.D.start) (n := n) (by omega) (by omega) on gr
      (by unfold Ext.ageAt; rw [sp]; exact g2)
  · exfalso
    obtain ⟨r,r0,rQ,c,ep,ad'⟩ := claim_of (j := j) (y := y) (t := date a n) mem
    have hr : r = (j.s.Q:ℤ)-1 := ad'.symm.trans ad
    have e' : ((j.s.Q:ℤ)-1)*j.s.B = (j.s.Q:ℤ)*j.s.B-j.s.B := by ring
    have w0 : x-2*(j.s.next.B:ℤ) < y-r*j.s.B := by rw [hr,e',B.2.2]; linarith [B.1,B.2.1,B.2.2]
    have w1 : y-r*j.s.B < x+(j.s.next.B:ℤ) := by rw [hr,e']; linarith [B.1,B.2.1,B.2.2]
    have ee : endAddr j.s true = r := by rw [hr]; rfl
    obtain ⟨m,i,cs,_⟩ := (S.D.clean (z := y-r*j.s.B) (by linarith [B.1]) (by linarith [B.1])).rival_root g (D := true) (S.D.arms (by linarith [B.1]) (by linarith [B.1])) S.K S.R S.LO S.wide
      (S.D.band (by linarith) (by linarith [B.1])) (le_trans (by gcongr; norm_num) S.D.start) (n := n) (by omega)
      ((S.opened (z := y-r*j.s.B) (by linarith [B.1]) (by linarith [B.1])).imp (fun h => by omega) fun h i k => h _ (date_le.mpr k)) (by omega)
      (by rw [ee]; exact c) (by rw [ee]; unfold rowAge; rw [ep]; exact g1) (by rw [ee]; unfold rowAge; rw [ep]; exact g2) (by rw [ee,ep]; exact g3)
    exact S.no_row L cell bids un w0 w1 low high (by omega) le_rfl cs

/-- The bases near the target of the outer rival. -/
theorem Wideland.outer_bases (S : Wideland j x A lo a N T r₀ F E)
    (bids : ∀ t, A ≤ t → t ≤ A+2*j.s.next.high → bidsAt j (x+(j.s.next.B:ℤ)) true t)
    (w0 : x-2*(j.s.next.B:ℤ) < w+j.s.B) (w1 : w ≤ x-2*(j.s.next.B:ℤ)) {m i r m₁ N₁ N₂ : ℕ} (Z : Timing j T r₀ F E m i r m₁ N₁ N₂)
    (b : Stretch j w (date a m) (date a i) (j.s.Q/2)) : Rivalbases j (w+(j.s.Q:ℤ)*j.s.B) (a+r) N₁ m₁ N₁ := by
  have B := wide_body j
  have two := (stages j.s).1
  obtain ⟨s1,s2,s3,s4,s5,s6,s7,s8,s9⟩ := S.sizes
  have ro := S.room
  have wu : warmup j = 50*highN j.s := rfl
  have fl : fallN j = endN j+3*highN j.s+Window.seekN j := rfl
  have od := S.order
  have lg := S.long
  have ti : tidyN j r₀ = r₀+(bareN j+1000*(j.s.Q*highN j.s))+shortN j+3000*(j.s.Q*highN j.s) := rfl
  have fr : rivalN j = bareN j+earlyN j+4000*(j.s.Q*highN j.s) := rfl
  have cv : convN j = bareN j+1000*(j.s.Q*highN j.s) := rfl
  have cn : 533*(j.s.Q*highN j.s)+highN j.s+Window.seekN j ≤ Ext.clearN j := by unfold Ext.clearN; omega
  have h0 : 0 < j.s.high := by rw [← high_cast]; exact_mod_cast s2
  obtain ⟨hr,z2,z3,z4,z5,z6,z7,z8,z9,z10,mr,z12⟩ := Z
  have e (n : ℕ) : date (a+r) n = date a (r+n) := date_shift ..
  have lom : lo ≤ date a m := (le_self_add.trans S.D.start).trans (date_le.mpr (Nat.zero_le _))
  have st : date a m+57000000*j.s.high ≤ date a r := by
    refine le_trans (le_of_eq ?_) (date_le.mpr mr)
    rw [date_add]; push_cast; rw [high_cast]
  have E₁ : Dryzone j x (a+r) N₁ (date a m) := S.D.later (by omega) lom st
  have qB := B.2.2
  have stood : ∀ n, n ≤ N₁ → upright j w (date (a+r) n) := fun n nN => by
    have : date (a+r) n ∈ Set.Icc (date a m) (date a i) := by
      rw [e]; exact ⟨date_le.mpr (by omega),date_le.mpr (by omega)⟩
    exact whole.upright (whole_of_cohort (b.strip.rows _ this).cohort)
  rw [← qB]
  refine ⟨le_rfl,fun z z0 z1 => E₁.clean (by linarith [B.1]) (by linarith [B.1]),fun z z0 z1 n n0 n1 => ?_,fun z z0 z1 n n0 n1 => ?_,fun z z0 z1 n n0 n1 => ?_⟩
  · have h := S.D.tidy S.R4 S.R5 S.LO S.K S.wide S.back (S.support bids) (z := z) (by linarith [B.1]) (by linarith [B.1])
      (by linarith [B.1]) (by linarith [B.1]) ((S.opened (z := z) (by linarith [B.1]) (by linarith [B.1])).imp (fun h => by omega) fun h i k => h _ (date_le.mpr k))
      (r+n) (by omega) (by omega) (by omega)
    exact h.imp full_shift kept_shift.mpr
  · rw [← qB] at z0
    exact (E₁.clean (z := z) (by linarith [B.1]) (by linarith [B.1])).kept_out S.wide (by linarith : w < z).ne' (by rw [← qB]; linarith [B.1])
      (by rw [← qB]; linarith) stood (by omega) n (by omega) (by omega)
  · rw [← qB] at z1
    have near : |z-x| < (j.s.next.B:ℤ) := by rw [abs_lt]; constructor <;> linarith [B.1]
    rw [e]
    exact S.empty z near (r+n) (by omega) (by omega)

/-- The outer rival has a site. -/
theorem Wideland.outer_site (S : Wideland j x A lo a N T r₀ F E)
    (bids : ∀ t, A ≤ t → t ≤ A+2*j.s.next.high → bidsAt j (x+(j.s.next.B:ℤ)) true t)
    (w0 : x-2*(j.s.next.B:ℤ) < w+j.s.B) (w1 : w ≤ x-2*(j.s.next.B:ℤ)) {m i r m₁ N₁ N₂ : ℕ} (Z : Timing j T r₀ F E m i r m₁ N₁ N₂)
    (b : Stretch j w (date a m) (date a i) (j.s.Q/2)) : Rivalsite j w (a+r) N₁ m₁ N₁ (date a m) := by
  have B := wide_body j
  have two := (stages j.s).1
  obtain ⟨s1,s2,s3,s4,s5,s6,s7,s8,s9⟩ := S.sizes
  have ro := S.room
  have wu : warmup j = 50*highN j.s := rfl
  have fl : fallN j = endN j+3*highN j.s+Window.seekN j := rfl
  have od := S.order
  have lg := S.long
  have ti : tidyN j r₀ = r₀+(bareN j+1000*(j.s.Q*highN j.s))+shortN j+3000*(j.s.Q*highN j.s) := rfl
  have fr : rivalN j = bareN j+earlyN j+4000*(j.s.Q*highN j.s) := rfl
  have cv : convN j = bareN j+1000*(j.s.Q*highN j.s) := rfl
  have cn : 533*(j.s.Q*highN j.s)+highN j.s+Window.seekN j ≤ Ext.clearN j := by unfold Ext.clearN; omega
  have h0 : 0 < j.s.high := by rw [← high_cast]; exact_mod_cast s2
  have ba := S.outer_bases bids w0 w1 Z b
  obtain ⟨hr,z2,z3,z4,z5,z6,z7,z8,z9,z10,mr,z12⟩ := Z
  have e (n : ℕ) : date (a+r) n = date a (r+n) := date_shift ..
  have lom : lo ≤ date a m := (le_self_add.trans S.D.start).trans (date_le.mpr (Nat.zero_le _))
  have st : date a m+57000000*j.s.high ≤ date a r := by
    refine le_trans (le_of_eq ?_) (date_le.mpr mr)
    rw [date_add]; push_cast; rw [high_cast]
  have E₁ : Dryzone j x (a+r) N₁ (date a m) := S.D.later (by omega) lom st
  have qB := B.2.2
  have stood : ∀ n, n ≤ N₁ → upright j w (date (a+r) n) := fun n nN => by
    have : date (a+r) n ∈ Set.Icc (date a m) (date a i) := by
      rw [e]; exact ⟨date_le.mpr (by omega),date_le.mpr (by omega)⟩
    exact whole.upright (whole_of_cohort (b.strip.rows _ this).cohort)
  have ba0 := big_age S.D.fund
  have eS : stopAt j.s = j.s.U-10200000000*j.s.Q := rfl
  exact {
    land := fun z z1 z2 => by
      rw [add_mul,← qB] at z1
      rw [← qB] at z2
      exact E₁.clean_wide (by linarith [B.1]) (by linarith [B.1])
    wide := S.wide
    K := S.K
    st := stood
    dry := E₁.rim (by linarith) (by linarith [B.1])
    l₀ := lt_of_lt_of_le (by gcongr; exact lt_mul_of_one_lt_left h0 (by norm_num)) st
    calm := by omega
    late := by omega
    fit := by omega
    sU := by omega
    bases := ba }

/-- **Silence after an ask of the outer rival**, in the dates of the scene. -/
theorem Wideland.hushed (S : Wideland j x A lo a N T r₀ F E) (L : Law j.s j.M) (cell : L.cell = j.cell)
    (bids : ∀ t, A ≤ t → t ≤ A+2*j.s.next.high → bidsAt j (x+(j.s.next.B:ℤ)) true t)
    (w0 : x-2*(j.s.next.B:ℤ) < w+j.s.B) (w1 : w ≤ x-2*(j.s.next.B:ℤ)) {n m i : ℕ} (low : F+rivalN j+earlyN j+4000*(j.s.Q*highN j.s) ≤ n)
    (high : n+2*earlyN j+10000000002000*(j.s.Q*highN j.s) ≤ E) (c : casts j w a true n m i) (long : n+1100000000000*(j.s.Q*highN j.s) ≤ i)
    (ask : (j.data (w+2*(j.s.next.B:ℤ)-2*j.s.B) (date a n)).kind = .growth true) :
    (∀ q, n+(Window.seekN j+5480*(j.s.Q*highN j.s)) ≤ q → q ≤ n+(Window.seekN j+5600*(j.s.Q*highN j.s)) →
      j.M.L.present (j.h (w+2*(j.s.next.B:ℤ)-j.s.B) (date a q))) ∨
    ∀ q, n+(Window.seekN j+5480*(j.s.Q*highN j.s)) ≤ q → q ≤ n+(Window.seekN j+5600*(j.s.Q*highN j.s)) →
      (j.data (w+2*(j.s.next.B:ℤ)-2*j.s.B) (date a q)).kind = .growth true →
        stopAt j.s < (j.data (w+2*(j.s.next.B:ℤ)-2*j.s.B) (date a q)).core.val.age.val := by
  have B := wide_body j
  have two := (stages j.s).1
  obtain ⟨s1,s2,s3,s4,s5,s6,s7,s8,s9⟩ := S.sizes
  have ro := S.room
  have wu : warmup j = 50*highN j.s := rfl
  have fl : fallN j = endN j+3*highN j.s+Window.seekN j := rfl
  have od := S.order
  have lg := S.long
  have ti : tidyN j r₀ = r₀+(bareN j+1000*(j.s.Q*highN j.s))+shortN j+3000*(j.s.Q*highN j.s) := rfl
  have fr : rivalN j = bareN j+earlyN j+4000*(j.s.Q*highN j.s) := rfl
  have cv : convN j = bareN j+1000*(j.s.Q*highN j.s) := rfl
  have cn : 533*(j.s.Q*highN j.s)+highN j.s+Window.seekN j ≤ Ext.clearN j := by unfold Ext.clearN; omega
  have h0 : 0 < j.s.high := by rw [← high_cast]; exact_mod_cast s2
  obtain ⟨⟨_,mn,ni,_,_,b,_,up⟩,iq,flags⟩ := c
  rw [← low_cast,← date_add] at up
  obtain ⟨r,m₁,N₁,N₂,Z⟩ := S.timing_of (m := m) (i := i) (by omega) (by omega) (date_le.mp up)
  have early := S.young Z b (by linarith) (by linarith [B.1]) true
  have R := S.outer_site bids w0 w1 Z b
  obtain ⟨hr,z2,z3,z4,z5,z6,z7,z8,z9,z10,mr,z12⟩ := Z
  have e (n : ℕ) : date (a+r) n = date a (r+n) := date_shift ..
  have lom : lo ≤ date a m := (le_self_add.trans S.D.start).trans (date_le.mpr (Nat.zero_le _))
  have st : date a m+57000000*j.s.high ≤ date a r := by
    refine le_trans (le_of_eq ?_) (date_le.mpr mr)
    rw [date_add]; push_cast; rw [high_cast]
  have E₂ : Dryzone j x (a+r) (N-r) lo := S.D.later (by omega) le_rfl (S.D.start.trans (date_le.mpr (Nat.zero_le _)))
  have qB := B.2.2
  obtain ⟨n',hn⟩ : ∃ n', n = r+n' := ⟨n-r,by omega⟩
  have e1 : w+2*((j.s.Q:ℤ)*j.s.B) = w+2*(j.s.next.B:ℤ) := by rw [qB]
  have H := R.hush (n₀ := n') b flags (le_trans (by gcongr; norm_num) (by rw [e]; exact st : date a m+57000000*j.s.high ≤ date (a+r) 0)) (by rw [e,← hr])
    (by rw [e,← Nat.add_assoc,← hr]; exact date_lt.mpr (Nat.lt_succ_self _)) L cell S.big early (by
      have := ratio j.s
      have : 402*(j.s.Q*highN j.s) ≤ 403*(j.s.Q*lowN j.s) := by
        have := Nat.mul_le_mul_left j.s.Q this
        linarith
      omega) (fun z z0 z1 h k k0 kQ rp h1 h2 => by
      rw [← qB] at z0 z1
      exact E₂.turns S.R4 S.R5 S.K S.wide (r₀ := 0) (S.back.trans (by rw [e]; exact date_le.mpr (by omega))) (o := x+(j.s.next.B:ℤ)) (T := m₁-(convN j+2900*(j.s.Q*highN j.s))) (S := N₁)
        (fun n n0 n1 => by rw [e]; exact S.support bids (r+n) (by omega) (by omega)) (by linarith [B.1]) (by linarith [B.1]) (by linarith [B.1]) (by linarith [B.1])
        k0 kQ rp (by omega) h2 (by omega))
    (fun y y0 y1 i i0 i1 sh => by
      rw [e1] at y0 y1
      rw [e] at sh
      exact S.no_left (y := y) (by linarith [B.1]) (by linarith [B.1]) (n := r+i) (by omega) (by omega) sh.1)
    (by omega) (by omega) (by rw [e1,e,← hn]; exact ask) (by omega)
  rw [e1] at H
  refine H.imp (fun H q q1 q2 => ?_) (fun H q q1 q2 => ?_) <;>
  · obtain ⟨q',rfl⟩ : ∃ q', q = r+q' := ⟨q-r,by omega⟩
    have h := H q' (by omega) (by omega) (by omega)
    rwa [e] at h

end
end Gacs.Paper.SteadyBirth
