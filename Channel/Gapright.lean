module

public import Channel.Hushed
public import Channel.Gapleft
public import Channel.Shortback
public import Cont.Rightfill

/-! §21.4, case B. **In its growth ages the row r fills the short gap to its left**, as `right_fill`, if no growth cell of e stands there. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open Gacs.Paper.Frontier.WorkBand Stage.Ballot
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {e r y : ℤ} {a N n K : ℕ} {lo lo' hi : Time}

/-- A channel cell of an arm of a clean row is not in its growth ages. -/
theorem Gap.safe_old_right (G : Gap j e r a N) (A : armSites j r a N) (dry : j.rimClear r lo (date a N)) (l₀ : lo+j.s.high < date a 0)
    (K₀ : 4096 ≤ j.s.plan.K) {i : ℕ} (late : Ext.clearN j ≤ i) (calm : bareN j ≤ i) (iN : i ≤ N)
    (y0 : e+(j.s.Q:ℤ)*j.s.B ≤ y) (y1 : y < r) (ch : (j.data y (date a i)).kind = .channel false) :
    ¬growAt j.s < (j.data y (date a i)).core.val.age.val := by
  intro hi'
  have B0 : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have Q0 : (0:ℤ) ≤ (j.s.Q:ℤ)*j.s.B := by positivity
  have ap := G.apart
  have P : Clean j r a N := G.clean r (by linarith) (by linarith)
  obtain ⟨m,m0,mQ,ym,ad⟩ := G.arm_right y0 y1 late iN (.inl ch)
  have rn : (((j.s.Q-m).toNat:ℕ):ℤ) = j.s.Q-m := Int.toNat_of_nonneg (by omega)
  have sp : Ext.spot j (endOf j r false) false (((j.s.Q-m).toNat:ℕ):ℤ) = y := by
    rw [ym,rn]
    show pt j (pt j r 0) (-1*(j.s.Q-m)) = _
    unfold pt; ring
  have on : Ext.onAt j (endOf j r false) false a (j.s.Q-m).toNat i := by
    unfold Ext.onAt Ext.wing
    rw [sp,ch,ad,rn]
    refine ⟨by simp [Kind.extension],?_⟩
    unfold away
    simp only [Bool.false_eq_true,ite_false]
    ring
  have g := P.channels A dry l₀ K₀ G.wide calm iN on (by
    unfold Ext.ageAt
    rw [sp]
    exact lt_of_le_of_lt (Nat.sub_le _ _) hi')
  rw [sp,ch] at g
  exact Kind.noConfusion g

/-- **The row r fills the short gap.** a is a date of the settled part of the stretch, N the length to its end. -/
theorem gap_right_fill (L : Law j.s j.M) (cell : L.cell = j.cell) {pivot m₀ : ℕ} (b : Stretch j r lo hi pivot) (half : pivot = j.s.Q/2)
    (flags : ∀ t ∈ Set.Icc lo hi, ∀ i < j.s.Q, j.s.process < Ballot.ageAt j (Nineteen.place j.s r i) t →
      (j.cell (j.h (Nineteen.place j.s r i) t)).2.core.val.growing false = true)
    (dye : dyed j r lo hi)
    (G : Gap j e r a N) (A : armSites j r a N) (A' : armSites j e a N) (dry' : j.rimClear e lo' (date a N)) (l₀' : lo'+j.s.high < date a 0) (from₀ : lo+2818*j.s.high ≤ date a 0) (to₀ : date a N ≤ hi) (full : hi < date a (N+1))
    (K₀ : 4096 ≤ j.s.plan.K) (inside : e+(j.s.Q:ℤ)*j.s.B+(K:ℤ)*j.s.B ≤ r)
    (calm : bareN j ≤ m₀) (late : Ext.clearN j ≤ m₀) (_ : 533*(j.s.Q*highN j.s) ≤ m₀)
    (early : ∀ q, lo ≤ q → q ≤ date a (m₀+6*highN j.s+2) → heightAt j r (endIx j.s false) q ≤ growAt j.s)
    (still : ∀ y, e+(j.s.Q:ℤ)*j.s.B ≤ y → y < r → ∀ i, m₀ ≤ i → i ≤ N → (j.data y (date a i)).kind ≠ .growth true)
    (west : ∀ y, r-((K:ℤ)+3)*j.s.B < y → y ≤ r-((K:ℤ)+1)*j.s.B → ∀ q, date a m₀ ≤ q → q ≤ date a N →
      j.M.L.present (j.h y q) → ¬announces (L.look j.h y q) true ∧ ¬growingTo (L.look j.h y q) true) :
    ∃ (n : ℕ) (c v t : Time), n ≤ N ∧ date a m₀ < c ∧ c < v ∧ v ≤ c+j.s.high ∧ v ≤ t ∧ t ≤ v+((K+1:ℕ):Time)*pace j.M 1 ∧ t ≤ date a n ∧
      c+(growN j:Time)*j.s.high < date a (n+1) ∧
      growAt j.s < heightAt j r (endIx j.s false) c ∧
      (∀ q, lo ≤ q → q < c → heightAt j r (endIx j.s false) q ≤ growAt j.s) ∧
      ∀ q, t ≤ q → q ≤ date a n → ∀ k, k < K →
        j.M.L.present (j.h (r-((k+1:ℕ):ℤ)*j.s.B) q) ∧ (j.data (r-((k+1:ℕ):ℤ)*j.s.B) q).kind = .growth false ∧
          siblings (j.data (r-((k+1:ℕ):ℤ)*j.s.B) q).core.val (j.data (r-(k:ℤ)*j.s.B) q).core.val true := by
  subst half
  have wide := G.wide
  have B0 : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have q210 := (stages j.s).1
  have Q2 : (210:ℤ) ≤ j.s.Q := by exact_mod_cast q210
  have QB : 210*(j.s.B:ℤ) ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right Q2 B0.le
  have ap := G.apart
  have KQ : K < j.s.Q := by
    have h : (K:ℤ)*j.s.B < (j.s.Q:ℤ)*j.s.B := by have := G.short; linarith
    exact_mod_cast lt_of_mul_lt_mul_right h B0.le
  have hN := highN_pos j
  have hc : ((highN j.s:ℕ):Time) = j.s.high := high_cast j.s
  have H1 : (1:Time) ≤ j.s.high := by rw [← hc]; exact_mod_cast hN
  have up : j.M.P.upper = j.s.high := rfl
  have P : Clean j r a N := G.clean r (by linarith) (by linarith)
  have lined := lined_of_strip b.strip (a := a) (r := 0) (N := N) from₀ to₀
  have lo0 : lo ≤ date a 0 := le_self_add.trans from₀
  have dry : j.rimClear r lo (date a N) := fun x rx v l u => b.strip.dry x rx v l (u.trans to₀)
  have l₀ : lo+j.s.high < date a 0 := by
    refine lt_of_lt_of_le ?_ from₀
    have : (0:Time) < 2817*j.s.high := by positivity
    calc lo+j.s.high < lo+j.s.high+2817*j.s.high := lt_add_of_pos_right _ (mul_pos (by norm_num) (lt_of_lt_of_le one_pos H1))
      _ = _ := by ring
  have safe : ∀ y, e ≤ y → y ≤ r → ∀ q, date a 0 ≤ q → q ≤ date a N → guard j.M j.h y q true := by
    intro y y0 y1 q l u
    exact ((G.clean y (by linarith) (by linarith)).site0.tests y (.inl rfl) q (l.trans le_self_add) u).2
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
  have pay := fill_paid (j := j) (W := 0) (Nat.zero_le _) vc (by rw [← hm]; exact n1)
  have paid : v+((K+2:ℕ):Time)*pace j.M 1 ≤ date a n := by
    refine le_trans ?_ (le_self_add.trans (le_self_add.trans (le_self_add.trans pay)))
    gcongr
  have rp := left_place (j := j) (o := r)
  have mm : date a m₀ ≤ date a m₁ := date_le.mpr (by omega)
  have m1c : date a m₁ ≤ c := (date_le.mpr (by omega)).trans c0
  have pitch : ∀ k : ℕ, 1 ≤ k → k ≤ K → e+(j.s.Q:ℤ)*j.s.B ≤ r-k*j.s.B ∧ r-k*j.s.B < r := by
    intro k k1 kK
    have k1' : (1:ℤ)*j.s.B ≤ (k:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast k1) B0.le
    have kQ' : (k:ℤ)*j.s.B ≤ (K:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast kK) B0.le
    constructor <;> linarith
  -- no arm before the first wish
  have idle : ∀ k : ℕ, 1 ≤ k → k ≤ K → ∀ q, date a m₁ ≤ q → q ≤ date a m₁+j.s.high →
      (j.data (r-k*j.s.B) q).kind ≠ .growth false := by
    intro k k1 kK q l u bad
    have u' : q ≤ date a (m₁+highN j.s) := by rw [date_add,hc]; exact u
    obtain ⟨i,i0,i1,_,eq⟩ := at_date l u'
    have iN : i ≤ N := by
      have := date_lt.mp ((c0.trans (cT.trans top)).trans_lt full)
      omega
    rw [show j.data (r-k*j.s.B) q = j.data (r-k*j.s.B) (date a i) by unfold Stage.data; rw [eq]] at bad
    obtain ⟨y0,y1⟩ := pitch k k1 kK
    obtain ⟨r',r0,rQ,yr,ad⟩ := G.arm_right y0 y1 (n := i) (by omega) iN (.inr bad)
    refine P.armless (D := false) A dry l₀ K₀ wide (n := i) (by omega) iN ?_ ?_ k ?_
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
      have cf := compute_far P.fund K₀
      have gp := grow_place P.fund
      omega
    · have kr : r' = (j.s.Q:ℤ)-k := by
        unfold pt at yr
        have : ((j.s.Q:ℤ)-k)*j.s.B = r'*j.s.B := by linarith
        exact (mul_right_cancel₀ B0.ne' this).symm
      have sp : Ext.spot j (endOf j r false) false (k:ℤ) = r-k*j.s.B := by
        show pt j (pt j r 0) (-1*(k:ℤ)) = _
        unfold pt; ring
      unfold Ext.onAt Ext.wing
      rw [sp,bad,ad,kr]
      refine ⟨by simp [Kind.extension],?_⟩
      unfold away
      simp only [Bool.false_eq_true,ite_false]
      ring
  have giver₀ : giver j.M (r-j.s.B) false = Nineteen.place j.s r (endIx j.s false) := by
    rw [← rp]
    unfold giver Ten.shift
    simp only [Bool.not_false,ite_true]
    exact sub_add_cancel _ _
  obtain ⟨t,vt,tv,arm⟩ := short_back L cell G inside late m01 nN
    (by rw [up]; exact lt_of_le_of_lt le_add_self (l₀.trans_le (d0 m₀)))
    (fun y y0 y1 q l u => by
      obtain ⟨i,i0,i1,_,eq⟩ := at_date l u
      have eq' : j.data y q = j.data y (date a i) := by unfold Stage.data; rw [eq]
      unfold Meek
      rw [eq']
      exact ⟨still y y0 y1 i i0 (by omega),fun ch h => G.safe_old A' dry' l₀' K₀ (by omega) (by omega) (by omega) y0 y1 ch h.2.1⟩)
    (fun y y0 y1 q l u => west y y0 y1 q l (u.trans dN)) idle (v₀ := v) (m1c.trans cv.le)
    (fun q l u => by
      have h := before q (le_trans (by refine le_trans ?_ from₀; gcongr; norm_num) ((d0 m₁).trans l)) u
      rwa [← rp] at h)
    (fun q l u => by have h := ready q l (u.trans n0); rwa [← rp] at h)
    (fun q l u d f => (word q (cv.le.trans l) (u.trans n0) d f).2)
    (fun q l u on => by
      have g := safe (r-j.s.B) (by linarith) (by linarith) q ((d0 m₁).trans (m1c.trans (cv.le.trans l))) (u.trans dN)
      have h := ready_fits b false (loc.trans (cv.le.trans l)) (u.trans (n0.trans top)) (ready q l (u.trans n0)) giver₀ g on
      have e : L.look j.h (r-j.s.B) q =
          j.take (ports j.M.L (Ten.neighborhood j.M.L j.M.B (atTime j.h q) (r-j.s.B))) := by
        unfold Law.look; rw [cell]; rfl
      rw [e]; exact h)
    (dye.imp fun w f q l u => by
      have col := f q ⟨loc.trans (cv.le.trans l),u.trans (dN.trans to₀)⟩ _ (end_on j.s false).1 (above q (cv.le.trans l) (u.trans n0)).1
      rw [← rp] at col
      refine ⟨?_,col⟩
      obtain ⟨i,_,i1,_,eq⟩ := at_date ((d0 m₁).trans (m1c.trans (cv.le.trans l))) u
      rw [show j.data r q = j.data r (date a i) by unfold Stage.data; rw [eq]]
      have h := (lined.1.row i (Nat.zero_le _) (i1.trans nN) 0 le_rfl (by omega)).2.1
      rwa [show pt j r 0 = r by unfold pt; ring] at h)
    (fun m hm' q l u ch => by
      obtain ⟨i,i0,i1,_,eq⟩ := at_date l u
      rw [show j.data (r-((m+1:ℕ):ℤ)*j.s.B) q = j.data (r-((m+1:ℕ):ℤ)*j.s.B) (date a i) by unfold Stage.data; rw [eq]] at ch ⊢
      obtain ⟨y0,y1⟩ := pitch (m+1) (by omega) hm'
      exact fun h => G.safe_old_right A dry l₀ K₀ (by omega) (by omega) (by omega) y0 y1 ch h.2.1)
    paid
  exact ⟨n,c,v,t,nN,(date_le.mpr (by omega)).trans_lt cl,cv,vc,vt,tv,tv.trans (by
    refine le_trans ?_ paid
    gcongr; omega),n1,cTall,below,arm⟩

end
end Gacs.Paper.SteadyBirth
