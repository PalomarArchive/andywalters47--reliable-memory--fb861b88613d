module

public import Cont.Leftland
public import Cont.Armless
public import Cont.Rootfirst
public import Cont.Ripens
public import Cont.Holes
public import Cont.Dyed

/-! **A left sender fills the body.** `left_arm` with its inputs taken from the sender's own stretch: the first growth wish
(`first_root`), the bare land before it (`Clean.armless`), the handed address (`ready_fits`), the unfrozen root
(`lined_of_strip`). Left: the empty body and the far side (`east`).

WARNING: with `L`, as in `Leftland`: about a machine with the candidate rules R1-R3, not about the present one. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open Gacs.Paper.Frontier.WorkBand Stage.Ballot
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {o y z : ℤ} {a N n i : ℕ} {lo hi : Time}

/-- A clean strip gives the site at each base. -/
theorem Clean.site0 (C : Clean j y a N) : Ext.Site j y a N := by
  have h := ext_site (C.rowsites 0 le_rfl (by have := two_le j; omega))
  rwa [show pt j y 0 = y by unfold pt; ring] at h

/-- The clean land of a left sender o: from two bodies left of the target to three bodies right of o. -/
def landClean (j : Stage p d) (o : ℤ) (a N : ℕ) : Prop :=
  ∀ z, o-((j.s.Q:ℤ)+2)*j.s.B ≤ z → z ≤ o+3*((j.s.Q:ℤ)*j.s.B) → Clean j z a N

theorem landClean.arms (R : landClean j o a N) : armSites j o a N := by
  intro b k kQ
  have B0 : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have Q2 : (210:ℤ) ≤ j.s.Q := by exact_mod_cast (stages j.s).1
  have k0 : (0:ℤ) ≤ (k:ℤ)*j.s.B := by positivity
  have k1 : (k:ℤ)*j.s.B ≤ ((j.s.Q:ℤ)+1)*j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast kQ) B0.le
  have q1 : 210*(j.s.B:ℤ) ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right Q2 B0.le
  have e1 : ((j.s.Q:ℤ)+1)*j.s.B = (j.s.Q:ℤ)*j.s.B+j.s.B := by ring
  have e2 : ((j.s.Q:ℤ)+2)*j.s.B = (j.s.Q:ℤ)*j.s.B+2*j.s.B := by ring
  refine (R _ ?_ ?_).site0
  all_goals
    rw [e1] at k1
    cases b
    · have e : Ext.spot j (endOf j o false) false (k:ℤ) = o-(k:ℤ)*j.s.B := by
        show pt j (pt j o 0) (-1*(k:ℤ)) = _
        unfold pt; ring
      rw [e]
      try rw [e2]
      linarith
    · have e : Ext.spot j (endOf j o true) true (k:ℤ) = o+(j.s.Q:ℤ)*j.s.B-j.s.B+(k:ℤ)*j.s.B := by
        show pt j (pt j o ((j.s.Q:ℤ)-1)) (1*(k:ℤ)) = _
        unfold pt; ring
      rw [e]
      try rw [e2]
      linarith

theorem ageAt_root : Ext.ageAt j (endOf j o true) true a 0 i = heightAt j o (endIx j.s true) (date a i) := by
  have e : Ext.spot j (endOf j o true) true ((0:ℕ):ℤ) = Nineteen.place j.s o (endIx j.s true) := by
    rw [← rootAt_place]
    show pt j (pt j o ((j.s.Q:ℤ)-1)) (1*((0:ℕ):ℤ)) = pt j o ((j.s.Q:ℤ)-1)
    unfold pt; push_cast; ring
  unfold Ext.ageAt Ext.ageOf
  rw [e]
  rfl

/-- **A left sender fills the body beside it.** a is a date of the settled part of the stretch, N the length to its end. -/
theorem left_fill (L : Law j.s j.M) (cell : L.cell = j.cell) {pivot m₀ : ℕ} (b : Stretch j o lo hi pivot) (half : pivot = j.s.Q/2)
    (flags : ∀ t ∈ Set.Icc lo hi, ∀ i < j.s.Q, j.s.process < Ballot.ageAt j (Nineteen.place j.s o i) t →
      (j.cell (j.h (Nineteen.place j.s o i) t)).2.core.val.growing true = true)
    (dye : dyed j o lo hi)
    (R : landClean j o a N) (from₀ : lo+2818*j.s.high ≤ date a 0) (to₀ : date a N ≤ hi) (full : hi < date a (N+1))
    (wide : 160000000000000000 ≤ j.s.Q) (K : 4096 ≤ j.s.plan.K)
    (calm : bareN j ≤ m₀) (late : Ext.clearN j ≤ m₀) (fit : Ext.clearN j+warmup j ≤ N)
    (early : ∀ q, lo ≤ q → q ≤ date a (m₀+6*highN j.s+2) → heightAt j o (endIx j.s true) q ≤ growAt j.s)
    (far : farSide j o a N lo)
    (empty : ∀ i, m₀ ≤ i → i ≤ N → ∀ z, o+(j.s.Q:ℤ)*j.s.B ≤ z → z < o+2*((j.s.Q:ℤ)*j.s.B) → bare j z (date a i))
    (east : ∀ y, o+2*((j.s.Q:ℤ)*j.s.B) ≤ y → y < o+2*((j.s.Q:ℤ)*j.s.B)+2*j.s.B → ∀ q, date a m₀ ≤ q → q ≤ date a N →
      j.M.L.present (j.h y q) → glimpsed j.M j.h (o+2*((j.s.Q:ℤ)*j.s.B)-j.s.B) true y q → ¬announces (L.look j.h y q) false) :
    ∃ (n : ℕ) (c v t : Time), n ≤ N ∧ date a m₀ < c ∧ c < v ∧ v ≤ c+j.s.high ∧ v ≤ t ∧ t ≤ v+((j.s.Q+1:ℕ):Time)*pace j.M 1+(pauseN j:Time) ∧ t ≤ date a n ∧
      c+(growN j:Time)*j.s.high < date a (n+1) ∧
      growAt j.s < heightAt j o (endIx j.s true) c ∧
      (∀ q, c ≤ q → q ≤ date a n → growAt j.s < heightAt j o (endIx j.s true) q ∧
        heightAt j o (endIx j.s true) q ≤ growAt j.s+growR j+4) ∧
      (∃ i₀, m₀ ≤ i₀ ∧ date a i₀ ≤ c ∧ ∀ k : ℕ, 1 ≤ k → k ≤ j.s.Q → (j.data (rootAt j o+k*j.s.B) (date a i₀)).kind ≠ .growth true) ∧
      ∀ q, t ≤ q → q ≤ date a n → ∀ k, k < j.s.Q →
        j.M.L.present (j.h (rootAt j o+((k+1:ℕ):ℤ)*j.s.B) q) ∧ (j.data (rootAt j o+((k+1:ℕ):ℤ)*j.s.B) q).kind = .growth true ∧
          siblings (j.data (rootAt j o+((k+1:ℕ):ℤ)*j.s.B) q).core.val (j.data (rootAt j o+(k:ℤ)*j.s.B) q).core.val false := by
  subst half
  have B0 : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have q210 := (stages j.s).1
  have Q2 : (210:ℤ) ≤ j.s.Q := by exact_mod_cast q210
  have QB : 210*(j.s.B:ℤ) ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right Q2 B0.le
  have hN := highN_pos j
  have hc : ((highN j.s:ℕ):Time) = j.s.high := high_cast j.s
  have H1 : (1:Time) ≤ j.s.high := by rw [← hc]; exact_mod_cast hN
  have e1 : ((j.s.Q:ℤ)+2)*j.s.B = (j.s.Q:ℤ)*j.s.B+2*j.s.B := by ring
  have up : j.M.P.upper = j.s.high := rfl
  have clean : ∀ z, o-(j.s.Q:ℤ)*j.s.B < z → z < o+(j.s.Q:ℤ)*j.s.B → Clean j z a N := fun z l u =>
    R z (by rw [e1]; linarith) (by linarith)
  have P : Clean j o a N := clean o (by linarith) (by linarith)
  have lined := lined_of_strip b.strip (a := a) (r := 0) (N := N) from₀ to₀
  have st : ∀ i, i ≤ N → upright j o (date a i) := fun i iN k k0 kQ => (lined.1.row i (Nat.zero_le _) iN k k0 kQ).1
  have lo0 : lo ≤ date a 0 := le_self_add.trans from₀
  have dry : j.rimClear o lo (date a N) := fun x rx v l u => b.strip.dry x rx v l (u.trans to₀)
  have l₀ : lo+j.s.high < date a 0 := by
    refine lt_of_lt_of_le ?_ from₀
    have : (0:Time) < 2817*j.s.high := by positivity
    calc lo+j.s.high < lo+j.s.high+2817*j.s.high := lt_add_of_pos_right _ (mul_pos (by norm_num) (lt_of_lt_of_le one_pos H1))
      _ = _ := by ring
  have sites : ∀ y, o+(j.s.Q:ℤ)*j.s.B ≤ y → y < o+2*((j.s.Q:ℤ)*j.s.B) → ∀ i : ℤ, |i| ≤ j.s.Q → Ext.Site j (pt j y i) a N := by
    intro y y0 y1 i hi'
    have h := abs_le.mp hi'
    have h1 : i*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right h.2 B0.le
    have h2 : -(j.s.Q:ℤ)*j.s.B ≤ i*j.s.B := mul_le_mul_of_nonneg_right h.1 B0.le
    refine (R _ ?_ ?_).site0
    · unfold pt; rw [e1]; linarith
    · unfold pt; linarith
  have rt := rootAt_eq (j := j) (o := o)
  have safe : ∀ y, rootAt j o ≤ y → y < o+2*((j.s.Q:ℤ)*j.s.B)+2*j.s.B → ∀ q, date a 0 ≤ q → q ≤ date a N → guard j.M j.h y q true := by
    intro y y0 y1 q l u
    have S := (R y (by rw [e1]; rw [rt] at y0; linarith) (by linarith)).site0
    exact (S.tests y (.inl rfl) q (l.trans le_self_add) u).2
  have rear : ∀ y, |y-(rootAt j o)| ≤ (j.s.B:ℤ) → ∀ q, date a 0 ≤ q → q ≤ date a N → guard j.M j.h y q true := by
    intro y h q l u
    rw [abs_le] at h
    exact ((R y (by rw [e1]; rw [rt] at h; linarith [h.1]) (by rw [rt] at h; linarith [h.2])).site0.tests y (.inl rfl) q (l.trans le_self_add) u).2
  obtain ⟨c,v,cl,wm,cv,vc,top,below,above,before,ready,word⟩ := first_root b true flags (m := growN j) (r := growR j) (by unfold growN; omega)
    (grow_fit j) early (fun u q l uq qh near => stretch_rise b P from₀ to₀ full (end_on j.s true).1
      ((date_le.mpr (Nat.zero_le _)).trans l.le) uq qh near)
  obtain ⟨m,hm⟩ : ∃ m, m = growN j := ⟨_,rfl⟩
  rw [← hm] at top above ready word ⊢
  have loc : lo ≤ c := by
    have e : EarlyStrip.margin j lo = lo+2820*j.s.high := rfl
    rw [e] at wm
    exact le_self_add.trans wm.le
  have cT : c ≤ c+(m:Time)*j.s.high := le_self_add
  have cTall := (above c le_rfl cT).1
  -- the dates
  obtain ⟨m₁,e₁⟩ : ∃ m₁, ⌊c⌋₊ = a+(m₁+highN j.s+1) := by
    have h : a+(m₀+6*highN j.s+2) ≤ ⌊c⌋₊ := Nat.le_floor cl.le
    exact ⟨⌊c⌋₊-a-highN j.s-1,by omega⟩
  have m01 : m₀+4*highN j.s ≤ m₁ := by
    have h : a+(m₀+6*highN j.s+2) ≤ ⌊c⌋₊ := Nat.le_floor cl.le
    omega
  have c0 : date a (m₁+highN j.s+1) ≤ c := by unfold date; rw [← e₁]; exact Nat.floor_le zero_le
  have c1 : c < date a (m₁+highN j.s+2) := by
    have h := Nat.lt_floor_add_one c
    rw [e₁] at h
    unfold date
    exact_mod_cast h
  obtain ⟨n,en⟩ : ∃ n, ⌊c+(m:Time)*j.s.high⌋₊ = a+n := by
    have h : a+(m₀+6*highN j.s+2) ≤ ⌊c+(m:Time)*j.s.high⌋₊ := Nat.le_floor (cl.le.trans cT)
    exact ⟨⌊c+(m:Time)*j.s.high⌋₊-a,by omega⟩
  have n0 : date a n ≤ c+(m:Time)*j.s.high := by unfold date; rw [← en]; exact Nat.floor_le zero_le
  have n1 : c+(m:Time)*j.s.high < date a (n+1) := by
    have h := Nat.lt_floor_add_one (c+(m:Time)*j.s.high)
    rw [en] at h
    unfold date
    exact_mod_cast h
  have nN : n ≤ N := by
    have h := date_lt.mp ((n0.trans top).trans_lt full)
    omega
  have dN : date a n ≤ date a N := date_le.mpr nN
  have d0 : ∀ i, date a 0 ≤ date a i := fun i => date_le.mpr (Nat.zero_le i)
  have pay := fill_paid (j := j) (W := pauseN j) le_rfl vc (by rw [← hm]; exact n1)
  have paid : v+((j.s.Q+2:ℕ):Time)*pace j.M 1+(pauseN j:Time)+(pauseN j:Time) ≤ date a n := le_self_add.trans pay
  have rp := rootAt_place (j := j) (o := o)
  have mm : date a m₀ ≤ date a m₁ := date_le.mpr (by omega)
  have m1c : date a m₁ ≤ c := (date_le.mpr (by omega)).trans c0
  -- no arm before the first wish
  have idle : ∀ k : ℕ, 1 ≤ k → k ≤ j.s.Q → ∀ q, date a m₁ ≤ q → q ≤ date a m₁+j.s.high →
      (j.data (rootAt j o+k*j.s.B) q).kind ≠ .growth true := by
    intro k k1 kQ q l u bad
    have u' : q ≤ date a (m₁+highN j.s) := by rw [date_add,hc]; exact u
    obtain ⟨i,i0,i1,_,eq⟩ := at_date l u'
    have iN : i ≤ N := by
      have := date_lt.mp ((c0.trans (cT.trans top)).trans_lt full)
      omega
    rw [show j.data (rootAt j o+k*j.s.B) q = j.data (rootAt j o+k*j.s.B) (date a i) by unfold Stage.data; rw [eq]] at bad
    have k1' : (1:ℤ)*j.s.B ≤ (k:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast k1) B0.le
    have kQ' : (k:ℤ)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast kQ) B0.le
    have e2 : ((j.s.Q:ℤ)-1)*j.s.B = (j.s.Q:ℤ)*j.s.B-j.s.B := by ring
    rcases Ext.kinds_right sites clean wide st (n := i) (by omega) iN fit (empty i (by omega) iN) (y := rootAt j o+k*j.s.B)
      (by rw [rt,e2]; linarith) (by rw [rt]; linarith) with h|⟨_,r,r0,rQ,yr,ad⟩
    · rw [bad] at h; exact lt_irrefl _ h
    refine P.armless (D := true) R.arms dry l₀ K wide (n := i) (by omega) iN ?_ ?_ (r+1).toNat ?_
    · intro i' ii _
      rw [ageAt_root]
      exact below _ (lo0.trans (d0 i')) ((date_le.mpr (show i' ≤ m₁+highN j.s by omega)).trans_lt
        (lt_of_lt_of_le (date_lt.mpr (by omega)) c0))
    · intro i' near ii _
      rw [ageAt_root]
      have far : c ≤ date a i'+((801*j.s.Q+3:ℕ):Time)*j.s.high := by
        refine c1.le.trans ?_
        rw [← hc,← Nat.cast_mul,← date_add]
        refine date_le.mpr ?_
        have : (801*j.s.Q+3)*highN j.s = j.s.Q*(801*highN j.s)+3*highN j.s := by ring
        omega
      have on := (end_on j.s true).1
      have dr := b.drift on (lo0.trans (d0 i')) ((date_le.mpr (show i' ≤ m₁+highN j.s+1 by omega)).trans c0) (cT.trans top) far
      have cf := compute_far P.fund K
      have gp := grow_place P.fund
      omega
    · have rn : (((r+1).toNat:ℕ):ℤ) = r+1 := Int.toNat_of_nonneg (by omega)
      have sp : Ext.spot j (endOf j o true) true (((r+1).toNat:ℕ):ℤ) = rootAt j o+k*j.s.B := by
        rw [yr,rn]
        show pt j (pt j o ((j.s.Q:ℤ)-1)) (1*(r+1)) = _
        unfold pt; ring
      unfold Ext.onAt Ext.wing
      rw [sp,bad,ad,rn]
      refine ⟨by simp [Kind.extension],?_⟩
      unfold away
      simp only [ite_true]
      ring
  have giver₀ : giver j.M (rootAt j o+j.s.B) true = Nineteen.place j.s o (endIx j.s true) := by
    rw [← rp]
    unfold giver Ten.shift
    simp only [Bool.not_true,Bool.false_eq_true,ite_false]
    exact add_sub_cancel_right _ _
  obtain ⟨s₁,hole⟩ := pause_hole (n := n) (m₁ := m₁) (fun z l u => R z (by rw [e1]; linarith) u.le) far l₀ K wide st
    (by unfold Ext.clearN at late; omega) (by
      have h : date a n < date a (m₁+highN j.s+2+growN j*highN j.s) := by
        rw [date_add _ (m₁+highN j.s+2),Nat.cast_mul,hc,← hm]
        exact n0.trans_lt (by gcongr)
      have h := date_lt.mp h
      have g : growN j*highN j.s = 300000000000*(j.s.Q*highN j.s) := by unfold growN; ring
      have g2 := Nat.mul_le_mul_right (highN j.s) q210
      omega) nN
  obtain ⟨t,vt,tv,arm⟩ := left_arm L cell sites clean wide st late m01 nN fit
    (by rw [up]; exact lt_of_le_of_lt le_add_self (l₀.trans_le (d0 m₀))) P R.arms dry l₀ K calm
    (fun i i0 i1 => empty i i0 (i1.trans nN)) (fun y y0 y1 q l u => safe y y0 y1 q ((d0 _).trans l) (u.trans dN))
    (fun y h q l u => rear y h q ((d0 _).trans l) (u.trans dN))
    (fun y y0 y1 q l u => east y y0 y1 q l (u.trans dN)) idle (v₀ := v) (m1c.trans cv.le)
    (fun q l u => by
      rw [rp]
      refine before q (le_trans ?_ ((d0 m₁).trans l)) u
      refine le_trans ?_ from₀
      gcongr; norm_num)
    (fun q l u => by rw [rp]; exact ready q l (u.trans n0))
    (fun q l u d f => (word q (cv.le.trans l) (u.trans n0) d f).2)
    (fun q l u on => by
      have g := safe (rootAt j o+j.s.B) (by linarith) (by rw [rt]; linarith) q ((d0 m₁).trans (m1c.trans (cv.le.trans l))) (u.trans dN)
      have h := ready_fits b true (loc.trans (cv.le.trans l)) (u.trans (n0.trans top)) (ready q l (u.trans n0)) giver₀ g on
      have e : L.look j.h (rootAt j o+j.s.B) q =
          j.take (ports j.M.L (Ten.neighborhood j.M.L j.M.B (atTime j.h q) (rootAt j o+j.s.B))) := by
        unfold Law.look; rw [cell]; rfl
      rw [e]; exact h)
    (dye.imp fun w f q l u => by
      have col := f q ⟨loc.trans (cv.le.trans l),u.trans (dN.trans to₀)⟩ _ (end_on j.s true).1 (above q (cv.le.trans l) (u.trans n0)).1
      rw [← rp] at col
      refine ⟨?_,col⟩
      obtain ⟨i,_,i1,_,eq⟩ := at_date ((d0 m₁).trans (m1c.trans (cv.le.trans l))) u
      rw [show j.data (rootAt j o) q = j.data (rootAt j o) (date a i) by unfold Stage.data; rw [eq]]
      exact (lined.1.row i (Nat.zero_le _) (i1.trans nN) ((j.s.Q:ℤ)-1) (by omega) (by omega)).2.1)
    hole paid
  exact ⟨n,c,v,t,nN,(date_le.mpr (by omega)).trans_lt cl,cv,vc,vt,tv,tv.trans (by
    refine le_trans ?_ (le_self_add.trans paid)
    gcongr; omega),n1,cTall,
    fun q l u => above q l (u.trans n0),⟨m₁,by omega,m1c,fun k k1 kQ => idle k k1 kQ _ le_rfl le_self_add⟩,arm⟩

end
end Gacs.Paper.SteadyBirth
