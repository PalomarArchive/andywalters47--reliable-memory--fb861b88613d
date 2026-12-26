module

public import Cont.Rivalrow
public import Cont.Rivaltail
public import Cont.Rootrise

/-! **A young growth cell of an arm has an asking root close behind.** After the last date q at which the end cell of the row asks for growth, the
end cell is past `stopAt` up to the end of the stretch, which is long; so 5000X later every growth cell of the arm is past `stopAt` too, and stays
so as long as no end cell asks again. Hence a growth cell of age at most `stopAt` stands within 5001X of q, and inside the stretch (`Clean.rival_near`). -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open Gacs.Paper.Frontier.WorkBand Stage.Ballot
open scoped Classical ENNReal
noncomputable section

section floor
variable {p : Design} {d : ℝ} {j : Stage p d} {z o : ℤ} {a N n n₁ m i q : ℕ} {lo hi : Time} {D : Bool}

/-- **Once past `stopAt`, always past `stopAt`**: the growth cells of an arm, as long as the end cell of the row does not ask. -/
theorem Clean.arms_stay (C : Clean j z a N) (A : armSites j z a N) (dry : j.rimClear z lo (date a N)) (l : lo+j.s.high < date a 0)
    (K : 4096 ≤ j.s.plan.K) (wide : 160000000000000000 ≤ j.s.Q) (late : bareN j+highN j.s ≤ n₁)
    (start : ∀ i, n₁ ≤ i+highN j.s → i ≤ n₁ → ∀ m, 1 ≤ m → m ≤ j.s.Q → Ext.onAt j (endOf j z D) D a m i → stopAt j.s < Ext.ageAt j (endOf j z D) D a m i)
    (mute : ∀ q, n₁ ≤ q+highN j.s → q ≤ n → ¬asking j z a D q) :
    ∀ i, n₁ ≤ i → i ≤ n → i ≤ N → ∀ m, Ext.onAt j (endOf j z D) D a m i →
      (j.data (Ext.spot j (endOf j z D) D (m:ℤ)) (date a i)).kind = .growth D → stopAt j.s < Ext.ageAt j (endOf j z D) D a m i := by
  have F := C.fund
  have H1 := highN_pos j
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro nn nM nN m on gr
  have wf := Ext.wing_far on.1
  have wf' := on.2
  rcases Nat.eq_or_lt_of_le nn with rfl|nn'
  · exact start _ (by omega) le_rfl m (by omega) (by omega) on
  obtain ⟨n,rfl⟩ : ∃ r, n = r+1 := ⟨n-1,by omega⟩
  have S := A D m (by omega)
  have S' : Site j (Ext.spot j (endOf j z D) D (m:ℤ)) a N := ⟨S.fund,S.warm,S.tests⟩
  by_cases old : Ext.wing j (Ext.spot j (endOf j z D) D (m:ℤ)) D (date a n)
  · have both : ∀ i, n ≤ i → i ≤ n+1 → arm j (Ext.spot j (endOf j z D) D (m:ℤ)) (date a i) := fun i x y => by
      rcases (by omega : i = n ∨ i = n+1) with rfl|rfl
      · exact Ext.wing_arm old
      · exact Ext.wing_arm on.1
    have kp := S.keeps (m := n) (n := n+1) (by omega) nN fun i x y => both i x y
    have on0 : Ext.onAt j (endOf j z D) D a m n := ⟨old,by
      have ad' : ((j.data (Ext.spot j (endOf j z D) D (m:ℤ)) (date a n)).repair.addr.val:ℤ) =
        (j.data (Ext.spot j (endOf j z D) D (m:ℤ)) (date a (n+1))).repair.addr.val := kp.1
      rw [ad']; exact on.2⟩
    have kd := S'.kind_keep (m := n) (n := n+1) (by omega) nN both
    exact (ih n (by omega) (by omega) (by omega) (by omega) m on0 (Eq.trans kd gr)).trans_le kp.2
  · exfalso
    obtain ⟨u,r,gv,_⟩ := S.flags nN old gr
    have yng := S.young nN (fun h => old (by
      have kd := S'.kind_keep (m := n) (n := n+1) (by omega) nN fun i x y => by
        rcases (by omega : i = n ∨ i = n+1) with rfl|rfl
        · exact h
        · exact Ext.wing_arm on.1
      exact .inr (Eq.trans kd gr))) (Ext.wing_arm on.1)
    obtain ⟨q,q1,q2,_,st⟩ := read_floor r (by omega)
    rw [Ext.spot_in (by omega)] at gv
    have e : j.data (Ext.spot j (endOf j z D) D ((m-1:ℕ):ℤ)) u = j.data (Ext.spot j (endOf j z D) D ((m-1:ℕ):ℤ)) (date a q) :=
      congrArg (fun z => (j.cell z).2) (st _)
    have lv := gv.live
    have b := gv.body
    have ad := gv.addr
    have ag := gv.age
    obtain ⟨g1,g2⟩ := gv.grow gr
    rw [e] at lv b ad g1 g2 ag
    have aw : away j.s D (j.data (Ext.spot j (endOf j z D) D ((m-1:ℕ):ℤ)) (date a q)).repair.addr.val = (m:ℤ)-1 := by
      rw [ad,Ext.away_in,on.2]
    have kk := Ext.kin_at (D := D) lv b (by omega)
    rcases Nat.lt_or_ge 1 m with m2|m1
    · have on' : Ext.onAt j (endOf j z D) D a (m-1) q := ⟨kk.1 (by omega),by omega⟩
      have hi : growAt j.s < Ext.ageAt j (endOf j z D) D a (m-1) q := g2
      have old' : Ext.ageAt j (endOf j z D) D a (m-1) q ≤ stopAt j.s := by
        change (j.data (Ext.spot j (endOf j z D) D ((m-1:ℕ):ℤ)) (date a q)).repair.age.val ≤ _
        rw [ag]
        exact yng
      rcases Nat.lt_or_ge q n₁ with q3|q3
      · exact absurd (start q (by omega) q3.le (m-1) (by omega) (by omega) on') (by omega)
      · exact absurd (ih q (by omega) q3 (by omega) (by omega) (m-1) on'
          (C.channels A dry l K wide (by omega) (by omega) on' (by omega))) (by omega)
    · obtain rfl : m = 1 := by omega
      obtain ⟨mb,ad'⟩ := kk.2 (by omega)
      have e0 : Ext.spot j (endOf j z D) D ((1-1:ℕ):ℤ) = pt j z (endAddr j.s D) := low_spot
      rw [e0] at mb ad' g1 g2 ag
      refine mute q (by omega) (by omega) ⟨⟨mb,ad'⟩,g2,?_,g1⟩
      change (j.data (pt j z (endAddr j.s D)) (date a q)).repair.age.val ≤ _
      rw [ag]
      exact yng

/-- **Near the end of a stretch the end cell is near its last ages.** -/
theorem stretch_late (b : Stretch j o lo hi (j.s.Q/2)) (F : funded j.s) (from₀ : lo ≤ date a N) (to₀ : date a N ≤ hi) (full : hi < date a (N+1)) :
    linkAt j.s+1 < heightAt j o (endIx j.s true) (date a N) := by
  have two := two_le j
  have Q2 := (stages j.s).1
  have r1 := b.strip.rows hi ⟨from₀.trans to₀,le_rfl⟩
  have pq : j.s.Q/2 < j.s.Q := by omega
  have on : j.s.Q-1 < j.s.Q := by omega
  have move := pitch_distance (n := j.s.Q-j.s.Q/2) r1.2.1 on (j.s.Q/2) pq (by omega) (by omega)
  have late := b.late
  unfold belowAt at late
  simp only [ite_true] at late
  have step : hi ≤ date a N+((1:ℕ):Time)*j.s.high := by
    refine full.le.trans ?_
    rw [date_add]
    have H1 : (1:Time) ≤ j.s.high := by rw [← high_cast]; exact_mod_cast highN_pos j
    push_cast
    rw [one_mul]
    gcongr
  have dr := b.drift (i := endIx j.s true) (end_on j.s true).1 from₀ to₀ le_rfl step
  have e : heightAt j o (endIx j.s true) hi = (stateRow j.r j.h o hi (j.s.Q-1)).age.val := rfl
  rw [e] at dr
  unfold linkAt
  have := big_age F
  omega

/-- **From the growth ages to the end of the stretch it is long.** -/
theorem stretch_long (b : Stretch j o lo hi (j.s.Q/2)) (C : Clean j o a N) (from₀ : lo+2818*j.s.high ≤ date a 0) (to₀ : date a N ≤ hi)
    (full : hi < date a (N+1)) (qN : q ≤ N) (young : heightAt j o (endIx j.s true) (date a q) ≤ stopAt j.s) :
    q+1200000000000*(j.s.Q*highN j.s) ≤ N := by
  by_contra! c
  have d0 : ∀ i, date a 0 ≤ date a i := fun i => date_le.mpr (Nat.zero_le i)
  have e : growN j*highN j.s = 300000000000*(j.s.Q*highN j.s) := by unfold growN; ring
  have step (s : ℕ) (sN : s ≤ N) : heightAt j o (endIx j.s true) (date a (min (s+growN j*highN j.s) N)) ≤ heightAt j o (endIx j.s true) (date a s)+growR j :=
    stretch_rise b C from₀ to₀ full (end_on j.s true).1 (d0 s) (date_le.mpr (by omega)) ((date_le.mpr (min_le_right _ _)).trans to₀) (by
      rw [← high_cast,← Nat.cast_mul,← date_add]
      exact date_le.mpr (min_le_left _ _))
  have h1 := step q qN
  have h2 := step _ (min_le_right (q+growN j*highN j.s) N)
  have h3 := step _ (min_le_right (min (q+growN j*highN j.s) N+growN j*highN j.s) N)
  have h4 := step _ (min_le_right (min (min (q+growN j*highN j.s) N+growN j*highN j.s) N+growN j*highN j.s) N)
  rw [show min (min (min (min (q+growN j*highN j.s) N+growN j*highN j.s) N+growN j*highN j.s) N+growN j*highN j.s) N = N by omega] at h4
  have top := stretch_late b C.fund (le_self_add.trans (from₀.trans (d0 N))) to₀ full
  have eS : stopAt j.s = j.s.U-10200000000*j.s.Q := rfl
  have eL : linkAt j.s = j.s.U-2*j.s.Q := rfl
  have eR : growR j = 2300000000*j.s.Q := rfl
  have big := big_age C.fund
  have two := (stages j.s).1
  omega

/-- **The age of an end cell does not fall** over a stretch. -/
theorem stretch_mono (b : Stretch j o lo hi (j.s.Q/2)) (C : Clean j o a N) (from₀ : lo+2818*j.s.high ≤ date a 0) (to₀ : date a N ≤ hi)
    {k : ℤ} (k0 : 0 ≤ k) (kQ : k < j.s.Q) (e : 2*highN j.s ≤ q) (qn : q ≤ n) (nN : n ≤ N) : rowAge j o a k q ≤ rowAge j o a k n := by
  have lo0 : lo ≤ date a 0 := le_self_add.trans from₀
  have H := highN_pos j
  have W : Window j o (a+highN j.s) (N-highN j.s) := window_of_rows C (r := highN j.s) le_rfl (by omega) (fun i _ y =>
    rows_of_strip b.strip (lo0.trans (date_le.mpr (Nat.zero_le _))) ((date_le.mpr y).trans to₀))
  have L := lined_of_strip b.strip (a := a+highN j.s) (r := highN j.s) (N := N-highN j.s) (by rw [date_shift]; exact from₀.trans (date_le.mpr (Nat.zero_le _)))
    (by rw [date_shift,show highN j.s+(N-highN j.s) = N by omega]; exact to₀)
  have es (k : ℤ) (i : ℕ) : rowAge j o (a+highN j.s) k i = rowAge j o a k (highN j.s+i) := by unfold rowAge; rw [date_shift]
  induction n, qn using Nat.le_induction with
  | base => exact le_rfl
  | succ n qn ih =>
    refine (ih (by omega)).trans ?_
    obtain ⟨n',rfl⟩ : ∃ n', n = highN j.s+n' := ⟨n-highN j.s,by omega⟩
    have s := (W.row_step L.1 le_rfl k0 kQ (n := n') (by omega) (by omega)).1
    rw [es,es,← Nat.add_assoc] at s
    omega

end floor

variable (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {z : ℤ} {lo : Time} {a N n k : ℕ}

/-- **A young growth cell of an arm stands inside the stretch of its row**, long before the end. -/
theorem Clean.rival_near (C : Clean j z a N) (A : armSites j z a N) (K : 4096 ≤ j.s.plan.K) (R : 10000000000000000 ≤ j.s.plan.R)
    (LO : openLoose j) (wide : 160000000000000000 ≤ j.s.Q)
    (clear : j.clearBand z lo (splitEnd j.s (date a N))) (l : lo+56000001*j.s.high ≤ date a 0)
    (long : convN j+shortN j+ripeN j+bareN j+6000*(j.s.Q*highN j.s) ≤ n)
    (room : n+earlyN j ≤ N) (on : Ext.onAt j (endOf j z true) true a k n)
    (gr : (j.data (Ext.spot j (endOf j z true) true (k:ℤ)) (date a n)).kind = .growth true)
    (young : Ext.ageAt j (endOf j z true) true a k n ≤ stopAt j.s) :
    ∃ m i, casts j z a true n m i ∧ n+1100000000000*(j.s.Q*highN j.s) ≤ i := by
  have H := highN_pos j
  have two := (stages j.s).1
  have HX : 210*highN j.s ≤ j.s.Q*highN j.s := Nat.mul_le_mul_right _ two
  have h0 : 0 < j.s.high := by rw [← high_cast]; exact_mod_cast H
  have H1 : lo+j.s.high < date a 0 := by
    refine lt_of_lt_of_le ?_ l
    exact add_lt_add_right (by simpa using (mul_lt_mul_of_pos_right (by norm_num : (1:Time) < 56000001) h0)) lo
  have band : j.clearBand z lo (date a N) := clearBand_mono clear le_rfl (FinishSpan.end_later j.s (date a N))
  have dry : j.rimClear z lo (date a N) := j.outer_rim band
  have size := (period_size C.fund K).1
  have bs := (budget_sharp C.fund K R wide).2
  have op := (outset_time (j := j) wide size).2.2
  have ra := ratio j.s.next
  have ex : earlyN j = 1742400002132*(j.s.Q*highN j.s) := by change (132*13200000001+2000)*(j.s.Q*highN j.s) = _; norm_num
  have eS : stopAt j.s = j.s.U-10200000000*j.s.Q := rfl
  have cv : convN j = bareN j+1000*(j.s.Q*highN j.s) := rfl
  obtain ⟨q₀,_,qn₀,ask₀⟩ := C.arm_root g A K LO wide clear l long room on gr
  obtain ⟨q,hq⟩ : ∃ q, q = Nat.findGreatest (fun q => asking j z a true q) n := ⟨_,rfl⟩
  have ask : asking j z a true q := by rw [hq]; exact Nat.findGreatest_spec (P := fun q => asking j z a true q) qn₀ ask₀
  have qn : q ≤ n := by rw [hq]; exact Nat.findGreatest_le n
  have q0 : q₀ ≤ q := by rw [hq]; exact Nat.le_findGreatest qn₀ ask₀
  have last : ∀ q', q < q' → q' ≤ n → ¬asking j z a true q' := fun q' h1 h2 => Nat.findGreatest_is_greatest (by rw [← hq]; exact h1) h2
  obtain ⟨c,g1,g2,fl⟩ := ask
  obtain ⟨m,i,cs,iN⟩ := C.rival_root g A K R LO wide clear l (n := q) (by omega) (.inl (by omega)) (by omega) c g1 g2 fl
  obtain ⟨⟨m3,mq,qi,ir,on',b,paid,up⟩,iq,flags⟩ := id cs
  rw [← low_cast,← date_add] at up
  have up' := date_le.mp up
  have ee : ((endIx j.s true:ℕ):ℤ) = endAddr j.s true := (end_on j.s true).2.2
  have eh (n : ℕ) : heightAt j z (endIx j.s true) (date a n) = rowAge j z a (endAddr j.s true) n := by
    change rowAge j z a ((endIx j.s true:ℕ):ℤ) n = _
    rw [ee]
  -- the strip of the stretch
  obtain ⟨m',hm⟩ : ∃ m', m' = m+2818*highN j.s := ⟨_,rfl⟩
  obtain ⟨M,hM⟩ : ∃ M, i = m'+M := ⟨i-m',by omega⟩
  have es (n : ℕ) : date (a+m') n = date a (m'+n) := date_shift ..
  have from₀ : date a m+2818*j.s.high ≤ date (a+m') 0 := by rw [es,Nat.add_zero,hm,date_add]; push_cast; rw [high_cast]
  have to₀ : date (a+m') M ≤ date a i := by rw [es,hM]
  have full : date a i < date (a+m') (M+1) := by rw [es]; exact date_lt.mpr (by omega)
  obtain ⟨q',hq'⟩ : ∃ q', q = m'+q' := ⟨q-m',by omega⟩
  have C' : Clean j z (a+m') M := C.part (by omega)
  have A' : armSites j z (a+m') M := fun b k kQ => site_trunc (A.shift (r := m') (by omega) b k kQ) (by omega)
  have lg := stretch_long b C' from₀ to₀ full (q := q') (by omega) (by rw [es,← hq',eh]; exact g2)
  have er (k : ℤ) (n : ℕ) : rowAge j z (a+m') k n = rowAge j z a k (m'+n) := by unfold rowAge; rw [date_shift]
  have ea : endAddr j.s true = (j.s.Q:ℤ)-1 := rfl
  have near : n ≤ q+5010*(j.s.Q*highN j.s) := by
    by_contra! far
    -- after q the end cell is past the growth ages
    have next : stopAt j.s < rowAge j z a (endAddr j.s true) (q+1) := by
      by_contra! low
      have mo := stretch_mono b C' from₀ to₀ (k := (j.s.Q:ℤ)-1) (by omega) (by omega) (q := q') (n := q'+1) (by omega) (by omega) (by omega)
      rw [er,er,← Nat.add_assoc,← hq',← ea] at mo
      have t1 : date a (q+1) ∈ Set.Icc (date a m) (date a i) := ⟨date_le.mpr (by omega),date_le.mpr (by omega)⟩
      have w := whole_of_cohort (b.strip.rows _ t1).cohort
      have pl : Nineteen.place j.s z (endIx j.s true) = pt j z (endAddr j.s true) := by rw [pt_place,ee]
      have f := flags _ t1 (endIx j.s true) (end_on j.s true).1 (by
        change j.s.process < heightAt j z (endIx j.s true) (date a (q+1))
        rw [eh]
        exact (le_self_add.trans C.fund.fit.1).trans_lt (g1.trans_le mo))
      rw [pl] at f
      exact last (q+1) (by omega) (by omega) ⟨(whole.upright w) _ (by omega) (by omega),g1.trans_le mo,low,f⟩
    have past : ∀ n, q+1+3200*(j.s.Q*highN j.s) ≤ n → n ≤ i → stopAt j.s+8*j.s.Q < rowAge j z a (endAddr j.s true) n := by
      intro n x y
      obtain ⟨n',rfl⟩ : ∃ n', n = m'+n' := ⟨n-m',by omega⟩
      have h := past_root b C' A' size from₀ to₀ (i := q'+1) (n := n') (by omega) (by rw [er,← Nat.add_assoc,← hq',← ea]; exact next) (by omega) (by omega)
      rwa [er,← ea] at h
    obtain ⟨n₁,hn⟩ : ∃ n₁, n₁ = q+1+4900*(j.s.Q*highN j.s) := ⟨_,rfl⟩
    have st := C.arms_stay A dry H1 K wide (n₁ := n₁) (n := n) (D := true) (by omega) (fun r x y m₁ h1 h2 on => by
      refine Ext.arms_past (r := q+1+3200*(j.s.Q*highN j.s)) (N := i) (fun k kQ => site_trunc (A true k kQ) (by omega)) size (fun n x y _ => ?_) h1 h2
        (by omega) (by omega) (by omega) on
      rw [low_age]
      exact past n x y) (fun q' x y => last q' (by omega) y)
    exact absurd (st n (by omega) le_rfl (by omega) k on gr) (by omega)
  refine ⟨m,i,⟨⟨m3,by omega,by omega,ir,on',b,paid,by rw [← low_cast,← date_add]; exact up⟩,by omega,flags⟩,by omega⟩

end
end Gacs.Paper.SteadyBirth
