module

public import Cont.Leftfill
public import Cont.Lasthop

/-! **A right sender fills the body**, as `left_fill`, under the two extra conditions of `right_arm`: nothing grows to the right over the body
(`still`) or from beyond it (`west`).

WARNING: with `L`, as in `Leftland`: about a machine with the candidate rules R1-R3, not about the present one. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open Gacs.Paper.Frontier.WorkBand Stage.Ballot
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {o y z : ℤ} {a N n i : ℕ} {lo hi : Time}

/-- The clean land of a right sender o: from three bodies left of o to two bodies right of o. -/
def landRight (j : Stage p d) (o : ℤ) (a N : ℕ) : Prop :=
  ∀ z, o-3*((j.s.Q:ℤ)*j.s.B) ≤ z → z ≤ o+2*((j.s.Q:ℤ)*j.s.B) → Clean j z a N

theorem landRight.arms (R : landRight j o a N) : armSites j o a N := by
  intro b k kQ
  have B0 : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have Q2 : (210:ℤ) ≤ j.s.Q := by exact_mod_cast (stages j.s).1
  have k0 : (0:ℤ) ≤ (k:ℤ)*j.s.B := by positivity
  have k1 : (k:ℤ)*j.s.B ≤ ((j.s.Q:ℤ)+1)*j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast kQ) B0.le
  have q1 : 210*(j.s.B:ℤ) ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right Q2 B0.le
  have e1 : ((j.s.Q:ℤ)+1)*j.s.B = (j.s.Q:ℤ)*j.s.B+j.s.B := by ring
  rw [e1] at k1
  cases b
  · have e : Ext.spot j (endOf j o false) false (k:ℤ) = o-(k:ℤ)*j.s.B := by
      show pt j (pt j o 0) (-1*(k:ℤ)) = _
      unfold pt; ring
    rw [e]
    exact (R _ (by linarith) (by linarith)).site0
  · have e : Ext.spot j (endOf j o true) true (k:ℤ) = o+(j.s.Q:ℤ)*j.s.B-j.s.B+(k:ℤ)*j.s.B := by
      show pt j (pt j o ((j.s.Q:ℤ)-1)) (1*(k:ℤ)) = _
      unfold pt; ring
    rw [e]
    exact (R _ (by linarith) (by linarith)).site0

theorem ageAt_left : Ext.ageAt j (endOf j o false) false a 0 i = heightAt j o (endIx j.s false) (date a i) := by
  have e : Ext.spot j (endOf j o false) false ((0:ℕ):ℤ) = Nineteen.place j.s o (endIx j.s false) := by
    rw [← left_place]
    show pt j (pt j o 0) (-1*((0:ℕ):ℤ)) = o
    unfold pt; push_cast; ring
  unfold Ext.ageAt Ext.ageOf
  rw [e]
  rfl

/-- **A right sender fills the body beside it.** a is a date of the settled part of the stretch, N the length to its end. -/
theorem right_fill (L : Law j.s j.M) (cell : L.cell = j.cell) {pivot m₀ : ℕ} (b : Stretch j o lo hi pivot) (half : pivot = j.s.Q/2)
    (flags : ∀ t ∈ Set.Icc lo hi, ∀ i < j.s.Q, j.s.process < Ballot.ageAt j (Nineteen.place j.s o i) t →
      (j.cell (j.h (Nineteen.place j.s o i) t)).2.core.val.growing false = true)
    (dye : dyed j o lo hi)
    (R : landRight j o a N) (from₀ : lo+2818*j.s.high ≤ date a 0) (to₀ : date a N ≤ hi) (full : hi < date a (N+1))
    (wide : 160000000000000000 ≤ j.s.Q) (K : 4096 ≤ j.s.plan.K)
    (calm : bareN j ≤ m₀) (late : Ext.clearN j ≤ m₀) (fit : Ext.clearN j+warmup j ≤ N)
    (early : ∀ q, lo ≤ q → q ≤ date a (m₀+6*highN j.s+2) → heightAt j o (endIx j.s false) q ≤ growAt j.s)
    (empty : ∀ i, m₀ ≤ i → i ≤ N → ∀ z, o-2*((j.s.Q:ℤ)*j.s.B) < z → z ≤ o-(j.s.Q:ℤ)*j.s.B → bare j z (date a i))
    (still : ∀ y, o-((j.s.Q:ℤ)+1)*j.s.B < y → y < o → ∀ q, date a m₀ ≤ q → q ≤ date a N → Meek j y q)
    (west : Westcalm L o a m₀ N) :
    ∃ (n : ℕ) (c v t : Time), n ≤ N ∧ date a m₀ < c ∧ c < v ∧ v ≤ c+j.s.high ∧ v ≤ t ∧ t ≤ v+((j.s.Q+2:ℕ):Time)*pace j.M 1+(pauseN j:Time) ∧ t ≤ date a n ∧
      c+(growN j:Time)*j.s.high < date a (n+1) ∧
      growAt j.s < heightAt j o (endIx j.s false) c ∧
      (∀ q, c ≤ q → q ≤ date a n → growAt j.s < heightAt j o (endIx j.s false) q ∧
        heightAt j o (endIx j.s false) q ≤ growAt j.s+growR j+4) ∧
      (∃ i₀, m₀ ≤ i₀ ∧ date a i₀ ≤ c ∧ ∀ k : ℕ, 1 ≤ k → k ≤ j.s.Q → (j.data (o-k*j.s.B) (date a i₀)).kind ≠ .growth false) ∧
      ∀ q, t ≤ q → q ≤ date a n → ∀ k, k < j.s.Q →
        j.M.L.present (j.h (o-((k+1:ℕ):ℤ)*j.s.B) q) ∧ (j.data (o-((k+1:ℕ):ℤ)*j.s.B) q).kind = .growth false ∧
          siblings (j.data (o-((k+1:ℕ):ℤ)*j.s.B) q).core.val (j.data (o-(k:ℤ)*j.s.B) q).core.val true := by
  subst half
  have B0 : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have q210 := (stages j.s).1
  have Q2 : (210:ℤ) ≤ j.s.Q := by exact_mod_cast q210
  have QB : 210*(j.s.B:ℤ) ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right Q2 B0.le
  have hN := highN_pos j
  have hc : ((highN j.s:ℕ):Time) = j.s.high := high_cast j.s
  have H1 : (1:Time) ≤ j.s.high := by rw [← hc]; exact_mod_cast hN
  have up : j.M.P.upper = j.s.high := rfl
  have clean : ∀ z, o-(j.s.Q:ℤ)*j.s.B < z → z < o+(j.s.Q:ℤ)*j.s.B → Clean j z a N := fun z l u =>
    R z (by linarith) (by linarith)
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
  have e4 : ((j.s.Q:ℤ)+1)*j.s.B = (j.s.Q:ℤ)*j.s.B+j.s.B := by ring
  have e3 : ((j.s.Q:ℤ)+3)*j.s.B = (j.s.Q:ℤ)*j.s.B+3*j.s.B := by ring
  have sites : ∀ y, o-((j.s.Q:ℤ)+1)*j.s.B < y → y < o → ∀ i : ℤ, |i| ≤ j.s.Q → Ext.Site j (pt j y i) a N := by
    intro y y0 y1 i hi'
    rw [e4] at y0
    have h := abs_le.mp hi'
    have h1 : i*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right h.2 B0.le
    have h2 : -(j.s.Q:ℤ)*j.s.B ≤ i*j.s.B := mul_le_mul_of_nonneg_right h.1 B0.le
    refine (R _ ?_ ?_).site0
    · unfold pt; linarith
    · unfold pt; linarith
  have safe : ∀ y, o-((j.s.Q:ℤ)+3)*j.s.B < y → y ≤ o → ∀ q, date a 0 ≤ q → q ≤ date a N → guard j.M j.h y q true := by
    intro y y0 y1 q l u
    rw [e3] at y0
    have S := (R y (by linarith) (by linarith)).site0
    exact (S.tests y (.inl rfl) q (l.trans le_self_add) u).2
  have rear : ∀ y, |y-(o)| ≤ (j.s.B:ℤ) → ∀ q, date a 0 ≤ q → q ≤ date a N → guard j.M j.h y q true := by
    intro y h q l u
    rw [abs_le] at h
    exact ((R y (by linarith [h.1]) (by linarith [h.2])).site0.tests y (.inl rfl) q (l.trans le_self_add) u).2
  obtain ⟨c,v,cl,wm,cv,vc,top,below,above,before,ready,word⟩ := first_root b false flags (m := growN j) (r := growR j) (by unfold growN; omega)
    (grow_fit j) early (fun u q l uq qh near => stretch_rise b P from₀ to₀ full (end_on j.s false).1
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
  have one : pace j.M 1 ≤ (pauseN j:Time) := by
    have ps := pace_small (c := 1) (by norm_num)
    have pe : pace j.M 1 = ((3*growDelay+1440+1:ℕ):Time)*j.s.high := rfl
    rw [pe,← hc,← Nat.cast_mul]
    refine Nat.cast_le.mpr ((Nat.mul_le_mul_right _ ps).trans ?_)
    have w : pauseN j = 102010000533*(j.s.Q*highN j.s) := by
      change 102010000000*(j.s.Q*highN j.s)+533*(j.s.Q*highN j.s) = _
      ring
    have := Nat.mul_le_mul_right (highN j.s) wide
    omega
  have paid : v+((j.s.Q+3:ℕ):Time)*pace j.M 1+(pauseN j:Time) ≤ date a n := by
    refine le_trans ?_ (le_self_add.trans pay)
    calc _ = v+((j.s.Q+2:ℕ):Time)*pace j.M 1+pace j.M 1+(pauseN j:Time) := by push_cast; ring
      _ ≤ _ := by gcongr
  have rp := left_place (j := j) (o := o)
  have mm : date a m₀ ≤ date a m₁ := date_le.mpr (by omega)
  have m1c : date a m₁ ≤ c := (date_le.mpr (by omega)).trans c0
  -- no arm before the first wish
  have idle : ∀ k : ℕ, 1 ≤ k → k ≤ j.s.Q → ∀ q, date a m₁ ≤ q → q ≤ date a m₁+j.s.high →
      (j.data (o-k*j.s.B) q).kind ≠ .growth false := by
    intro k k1 kQ q l u bad
    have u' : q ≤ date a (m₁+highN j.s) := by rw [date_add,hc]; exact u
    obtain ⟨i,i0,i1,_,eq⟩ := at_date l u'
    have iN : i ≤ N := by
      have := date_lt.mp ((c0.trans (cT.trans top)).trans_lt full)
      omega
    rw [show j.data (o-k*j.s.B) q = j.data (o-k*j.s.B) (date a i) by unfold Stage.data; rw [eq]] at bad
    have k1' : (1:ℤ)*j.s.B ≤ (k:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast k1) B0.le
    have kQ' : (k:ℤ)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast kQ) B0.le
    have e2 : ((j.s.Q:ℤ)-1)*j.s.B = (j.s.Q:ℤ)*j.s.B-j.s.B := by ring
    have sq : (j.data (o-k*j.s.B) (date a i)).kind ≠ .growth true := by rw [bad]; exact fun h => Kind.noConfusion h (fun h => Bool.noConfusion h)
    rcases Ext.kinds_left sites clean wide st (n := i) (by omega) iN fit (empty i (by omega) iN) (y := o-k*j.s.B) sq
      (by rw [e4]; linarith) (by linarith) with h|⟨_,r,r0,rQ,yr,ad⟩
    · rw [bad] at h; exact lt_irrefl _ h
    have kr : r = (j.s.Q:ℤ)-k := by
      unfold pt at yr
      have : ((j.s.Q:ℤ)-k)*j.s.B = r*j.s.B := by linarith
      exact (mul_right_cancel₀ B0.ne' this).symm
    refine P.armless (D := false) R.arms dry l₀ K wide (n := i) (by omega) iN ?_ ?_ k ?_
    · intro i' ii _
      rw [ageAt_left]
      exact below _ (lo0.trans (d0 i')) ((date_le.mpr (show i' ≤ m₁+highN j.s by omega)).trans_lt
        (lt_of_lt_of_le (date_lt.mpr (by omega)) c0))
    · intro i' near ii _
      rw [ageAt_left]
      have far : c ≤ date a i'+((801*j.s.Q+3:ℕ):Time)*j.s.high := by
        refine c1.le.trans ?_
        rw [← hc,← Nat.cast_mul,← date_add]
        refine date_le.mpr ?_
        have : (801*j.s.Q+3)*highN j.s = j.s.Q*(801*highN j.s)+3*highN j.s := by ring
        omega
      have on := (end_on j.s false).1
      have dr := b.drift on (lo0.trans (d0 i')) ((date_le.mpr (show i' ≤ m₁+highN j.s+1 by omega)).trans c0) (cT.trans top) far
      have cf := compute_far P.fund K
      have gp := grow_place P.fund
      omega
    · have sp : Ext.spot j (endOf j o false) false (k:ℤ) = o-k*j.s.B := by
        show pt j (pt j o 0) (-1*(k:ℤ)) = _
        unfold pt; ring
      unfold Ext.onAt Ext.wing
      rw [sp,bad,ad,kr]
      refine ⟨by simp [Kind.extension],?_⟩
      unfold away
      simp only [Bool.false_eq_true,ite_false]
      ring
  have giver₀ : giver j.M (o-j.s.B) false = Nineteen.place j.s o (endIx j.s false) := by
    rw [← rp]
    unfold giver Ten.shift
    simp only [Bool.not_false,ite_true]
    exact sub_add_cancel _ _
  have wordy (y : ℤ) (q : Time) : L.look j.h y q = j.take (ports j.M.L (Ten.neighborhood j.M.L j.M.B (atTime j.h q) y)) := by
    unfold Law.look; rw [cell]; rfl
  have site : Rightsite j o a N m₀ n lo := {
    sites := sites, clean := clean, wide := wide, st := st, late := late, nN := nN, fit := fit
    warm := by rw [up]; exact lt_of_le_of_lt le_add_self (l₀.trans_le (d0 m₀))
    P := P, A := R.arms, dry := dry, l₀ := l₀, K := K, calm := calm
    empty := fun i i0 i1 => empty i i0 (i1.trans nN)
    safe := fun y y0 y1 q l u => safe y y0 y1 q ((d0 _).trans l) (u.trans dN)
    rear := fun y h q l u => rear y h q ((d0 _).trans l) (u.trans dN)
    still := fun y y0 y1 q l u => still y y0 y1 q l (u.trans dN) }
  obtain ⟨t,vt,tv,arm⟩ := site.arm L cell m01 (W := (pauseN j:Time)) (v₀ := v)
    (fun y y0 y1 q l u => west.near y y0 y1 q l (u.trans dN)) (fun y y0 y1 q l u => west.outer y y0 y1 q l (u.trans dN))
    idle (m1c.trans cv.le)
    (fun q l u => by
      have h := before q (le_trans (by refine le_trans ?_ from₀; gcongr; norm_num) ((d0 m₁).trans l)) u
      rwa [← rp] at h)
    (fun q l u => by have h := ready q l (u.trans n0); rwa [← rp] at h)
    (fun q l u d f => (word q (cv.le.trans l) (u.trans n0) d f).2)
    (fun q l u on => by
      have g := safe (o-j.s.B) (by rw [e3]; linarith) (by linarith) q ((d0 m₁).trans (m1c.trans (cv.le.trans l))) (u.trans dN)
      have h := ready_fits b false (loc.trans (cv.le.trans l)) (u.trans (n0.trans top)) (ready q l (u.trans n0)) giver₀ g on
      rw [wordy]; exact h)
    (dye.imp fun w f q l u => by
      have col := f q ⟨loc.trans (cv.le.trans l),u.trans (dN.trans to₀)⟩ _ (end_on j.s false).1 (above q (cv.le.trans l) (u.trans n0)).1
      rw [← rp] at col
      refine ⟨?_,col⟩
      obtain ⟨i,_,i1,_,eq⟩ := at_date ((d0 m₁).trans (m1c.trans (cv.le.trans l))) u
      rw [show j.data o q = j.data o (date a i) by unfold Stage.data; rw [eq]]
      have h := (lined.1.row i (Nat.zero_le _) (i1.trans nN) 0 le_rfl (by omega)).2.1
      rwa [show pt j o 0 = o by unfold pt; ring] at h)
    paid
    (fun b vb bv => west.silent b ((mm.trans m1c).trans (cv.le.trans vb)) (by
      refine le_trans ?_ (paid.trans dN)
      calc _ ≤ v+(j.s.Q:Time)*pace j.M 1+3*pace j.M 1+(pauseN j:Time) := by gcongr
        _ = _ := by push_cast; ring))
  exact ⟨n,c,v,t,nN,(date_le.mpr (by omega)).trans_lt cl,cv,vc,vt,tv,tv.trans (by
    refine le_trans ?_ paid
    gcongr; norm_num),n1,cTall,
    fun q l u => above q l (u.trans n0),⟨m₁,by omega,m1c,fun k k1 kQ => idle k k1 kQ _ le_rfl le_self_add⟩,arm⟩

end
end Gacs.Paper.SteadyBirth
