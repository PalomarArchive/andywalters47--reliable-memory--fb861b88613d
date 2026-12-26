module

public import Cont.Rivalchain
public import Cont.Rivaltail

/-! **After a visible ask the rival is silent within a pause.** At n₀ the next-to-last pitch of the arm of the row o holds a growth cell.
If the root is still in its growth ages one search and 600X later, the arm is full by then, and stays full: the last pitch stands before
the next-to-last one. If not, all ages of the arm are over `stopAt` soon after.

WARNING: with `L`, as in `Leftland`: about a machine with the candidate rules R1-R3, not about the present one. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open Gacs.Paper.Frontier.WorkBand Stage.Ballot
open scoped Classical ENNReal
noncomputable section

variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {o y : ℤ} {a N m₀ N₁ n i s n₀ : ℕ} {t lo lo₁ hi : Time}

theorem Rivalbases.upto {u : ℤ} (V : Rivalbases j u a N m₀ N₁) (h : n ≤ N₁) : Rivalbases j u a N m₀ n :=
  ⟨h.trans V.le,V.clean,fun z z0 z1 i i0 i1 => V.tidy z z0 z1 i i0 (i1.trans h),fun z z0 z1 i i0 i1 => V.left z z0 z1 i i0 (i1.trans h),
    fun z z0 z1 i i0 i1 => V.right z z0 z1 i i0 (i1.trans h)⟩

namespace Rivalsite

theorem upto (S : Rivalsite j o a N m₀ N₁ lo) (h : n ≤ N₁) : Rivalsite j o a N m₀ n lo :=
  ⟨S.land,S.wide,S.K,S.st,S.dry,S.l₀,S.calm,S.late,S.fit,S.sU,S.bases.upto h⟩

variable (S : Rivalsite j o a N m₀ N₁ lo) (b : Stretch j o lo₁ hi (j.s.Q/2))
  (flags : ∀ t ∈ Set.Icc lo₁ hi, ∀ i < j.s.Q, j.s.process < Ballot.ageAt j (Nineteen.place j.s o i) t →
      (j.cell (j.h (Nineteen.place j.s o i) t)).2.core.val.growing true = true)
  (from₀ : lo₁+2818*j.s.high ≤ date a 0) (to₀ : date a N ≤ hi) (full : hi < date a (N+1))
include S b from₀ to₀

omit to₀ in
/-- **No arm before the root is in its growth ages**, if it is there soon after. -/
theorem free (n0 : m₀ ≤ n) (nN : n ≤ N) (low : ∀ i, i ≤ n → heightAt j o (endIx j.s true) (date a i) ≤ growAt j.s)
    {τ : Time} (l : date a n ≤ τ) (h : τ ≤ hi) (soon : τ ≤ date a n+((2000000000000*j.s.Q:ℕ):Time)*j.s.high) (up : growAt j.s < heightAt j o (endIx j.s true) τ)
    (y0 : o+(j.s.Q:ℤ)*j.s.B ≤ y) (y1 : y < o+2*((j.s.Q:ℤ)*j.s.B)) : (j.data y (date a n)).kind ≠ .growth true := by
  have lo0 : lo₁ ≤ date a 0 := le_self_add.trans from₀
  refine S.no_arm n0 nN low (fun i near ii => ?_) y0 y1
  have far : τ ≤ date a i+((2000000000801*j.s.Q:ℕ):Time)*j.s.high := by
    refine soon.trans ?_
    have e : date a n ≤ date a i+((801*j.s.Q:ℕ):Time)*j.s.high := by
      rw [← high_cast,← Nat.cast_mul,← date_add]
      refine date_le.mpr ?_
      have : 801*j.s.Q*highN j.s = j.s.Q*(801*highN j.s) := by ring
      omega
    calc _ ≤ date a i+((801*j.s.Q:ℕ):Time)*j.s.high+((2000000000000*j.s.Q:ℕ):Time)*j.s.high := by gcongr
      _ = _ := by push_cast; ring
  have dr := b.drift (end_on j.s true).1 (lo0.trans (date_le.mpr (Nat.zero_le i))) ((date_le.mpr ii).trans l) h far
  have cf := compute_far S.own.fund S.K
  have gp := grow_place S.own.fund
  have q1 := (stages j.s).1
  omega

include flags full

/-- **The arm is full one search after the ask**, as long as the root stays in its growth ages, and stays full. -/
theorem filled (L : Law j.s j.M) (cell : L.cell = j.cell)
    (early : ∀ q, lo₁ ≤ q → q ≤ date a (m₀+6*highN j.s+2) → heightAt j o (endIx j.s true) q ≤ growAt j.s)
    (size : N ≤ 5000000000000000*(j.s.Q*lowN j.s))
    (turns : ∀ z, o+(j.s.Q:ℤ)*j.s.B ≤ z → z < o+(j.s.Q:ℤ)*j.s.B+j.s.B → ∀ (h : ℕ) (k : ℤ), 0 ≤ k → k < j.s.Q → ripeAt j z k (date a h) →
      m₀ ≤ h → h ≤ N₁ → turning j z a h)
    (soft : ∀ y, o+2*((j.s.Q:ℤ)*j.s.B)-j.s.B ≤ y → y < o+2*((j.s.Q:ℤ)*j.s.B) → ∀ i, m₀ ≤ i → i ≤ N₁ → ¬shielded (j.data y (date a i)))
    (n0 : m₀ ≤ n₀) (old : N ≤ n₀+earlyN j) (ask : (j.data (o+2*((j.s.Q:ℤ)*j.s.B)-2*j.s.B) (date a n₀)).kind = .growth true)
    (room : n₀+(Window.seekN j+600*(j.s.Q*highN j.s)) ≤ N₁)
    (young : heightAt j o (endIx j.s true) (date a (n₀+(Window.seekN j+600*(j.s.Q*highN j.s)))) ≤ stopAt j.s) :
    ∀ q, n₀+(Window.seekN j+600*(j.s.Q*highN j.s)) ≤ q → q ≤ n₀+Window.seekN j+6000*(j.s.Q*highN j.s) → q ≤ N₁ →
      limbFull j (pt j o j.s.Q) a true q := by
  have B := wide_body j
  have q210 := (stages j.s).1
  have two := two_le j
  have H := highN_pos j
  have hc := high_cast j.s
  have HX : 160000000000000000*highN j.s ≤ j.s.Q*highN j.s := Nat.mul_le_mul_right _ S.wide
  have sk : Window.seekN j = 98000000000*(j.s.Q*highN j.s) := rfl
  have wu : warmup j = 50*highN j.s := rfl
  have ex : earlyN j = 1742400002132*(j.s.Q*highN j.s) := by change (132*13200000001+2000)*(j.s.Q*highN j.s) = _; norm_num
  have ps := pace_small (c := 0) (by norm_num)
  rw [Nat.add_zero] at ps
  obtain ⟨p,hp⟩ : ∃ p, p = 3*growDelay+1440 := ⟨_,rfl⟩
  rw [← hp] at ps
  have pH : p*highN j.s ≤ 1400000000*highN j.s := Nat.mul_le_mul_right _ ps
  obtain ⟨D,hD⟩ : ∃ D, D = Window.seekN j+600*(j.s.Q*highN j.s) := ⟨_,rfl⟩
  rw [← hD] at room young ⊢
  have nn := S.bases.le
  have late := S.late
  have cn : 533*(j.s.Q*highN j.s)+highN j.s+Window.seekN j ≤ Ext.clearN j := by unfold Ext.clearN; omega
  have lo0 : lo₁ ≤ date a 0 := le_self_add.trans from₀
  have d0 : ∀ i, date a 0 ≤ date a i := fun i => date_le.mpr (Nat.zero_le i)
  have rt := rootAt_eq (j := j) (o := o)
  have rp := rootAt_place (j := j) (o := o)
  have data_eq : ∀ y q, L.at' j.h y q = j.data y q := fun y q => by unfold Law.at' Stage.data; rw [cell]
  have up : j.M.P.upper = j.s.high := rfl
  -- the window of the root
  obtain ⟨c,v,wm,cv,vc,cT,below,above,rest⟩ := root_window b true flags
  have loc : lo₁ ≤ c := by
    have e : EarlyStrip.margin j lo₁ = lo₁+2820*j.s.high := rfl
    rw [e] at wm
    exact le_self_add.trans wm.le
  have cl : date a (m₀+6*highN j.s+2) < c := by
    by_contra! h
    exact absurd (early c loc h) (not_le.mpr (above c le_rfl cT))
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
  have ayN : o+(j.s.Q:ℤ)*j.s.B ≤ o+2*((j.s.Q:ℤ)*j.s.B)-2*j.s.B ∧ o+2*((j.s.Q:ℤ)*j.s.B)-2*j.s.B < o+2*((j.s.Q:ℤ)*j.s.B) := by
    constructor <;> linarith [B.1,B.2.1,B.2.2]
  have cn0 : c ≤ date a n₀ := by
    by_contra! h
    refine S.free b from₀ n0 (by omega) (fun i ii => below _ (lo0.trans (d0 i)) ((date_le.mpr ii).trans_lt h)) (τ := hi)
      ((date_le.mpr (by omega)).trans to₀) le_rfl ?_ (above hi cT le_rfl) ayN.1 ayN.2 ask
    refine full.le.trans ?_
    rw [← hc,← Nat.cast_mul,← date_add]
    refine date_le.mpr ?_
    have : 2000000000000*j.s.Q*highN j.s = 2000000000000*(j.s.Q*highN j.s) := by ring
    omega
  have m1n : m₁+highN j.s+1 ≤ n₀ := date_le.mp (c0.trans cn0)
  have m1c : date a m₁ ≤ c := (date_le.mpr (by omega)).trans c0
  have idle : ∀ y, o+(j.s.Q:ℤ)*j.s.B ≤ y → y < o+2*((j.s.Q:ℤ)*j.s.B) → ∀ q, date a m₁ ≤ q → q ≤ date a m₁+j.s.high → (j.data y q).kind ≠ .growth true := by
    intro y y0 y1 q l u bad
    have u' : q ≤ date a (m₁+highN j.s) := by rw [date_add,hc]; exact u
    obtain ⟨i,i0,i1,_,eq⟩ := at_date l u'
    rw [show j.data y q = j.data y (date a i) by unfold Stage.data; rw [eq]] at bad
    refine S.free b from₀ (by omega) (by omega) (fun i' ii => below _ (lo0.trans (d0 i')) ((date_lt.mpr (by omega)).trans_le c0)) (τ := c)
      ((date_le.mpr (by omega)).trans c0) cT ?_ (above c le_rfl cT) y0 y1 bad
    refine c1.le.trans ?_
    rw [← hc,← Nat.cast_mul,← date_add]
    refine date_le.mpr ?_
    have : 2000000000000*j.s.Q*highN j.s = 2000000000000*(j.s.Q*highN j.s) := by ring
    omega
  -- the root leads
  obtain ⟨t,ht⟩ : ∃ t, t = date a (n₀+D) := ⟨_,rfl⟩
  have tN : t ≤ date a N₁ := by rw [ht]; exact date_le.mpr room
  have tN' : t ≤ date a N := tN.trans (date_le.mpr nn)
  have cHt : c+j.s.high ≤ t := by
    rw [ht,date_add]
    gcongr
    rw [← hc]
    exact_mod_cast (by omega : highN j.s ≤ D)
  obtain ⟨before,ready,word⟩ := rest t cHt (tN'.trans to₀) (by rw [ht]; exact young)
  rw [← rp] at before ready
  have vt : v ≤ t := vc.trans cHt
  have loT : lo₁+2*j.s.high ≤ date a m₁ := (le_trans (by gcongr; norm_num) from₀).trans (d0 m₁)
  have m1v : date a m₁ ≤ v := m1c.trans cv.le
  have Lr : Leads' L j.h (rootAt j o) true (endAddr j.s true) (date a m₁) 0 v t :=
    root_leads L cell b (dyed_of b) from₀ to₀ (d0 m₁) m1v tN' (fun q l u => before q (loT.trans l) u) ready (fun q l u d f => (word q (cv.le.trans l) u d f).2)
      (fun q l u => S.safe (by linarith [B.1]) (by rw [rt]; linarith [B.1,B.2.1,B.2.2]) q ((d0 m₁).trans (m1v.trans l)) (u.trans tN'))
  have lead : date a m₀+2*j.s.high ≤ date a m₁ := by
    refine le_trans (le_of_eq ?_) (date_le.mpr (show m₀+2*highN j.s ≤ m₁ by omega))
    rw [date_add,Nat.cast_mul,hc]; norm_num
  have V := S.verge L cell lead tN
  have G := S.ground L cell lead tN (fun m m1 mQ q l u => by
    obtain ⟨i,rfl⟩ : ∃ i, m = i+1 := ⟨m-1,by omega⟩
    have pl := pitch_in (j := j) (o := o) (m := i) (by omega)
    exact idle _ pl.1 (by linarith [pl.2,B.1]) q l u)
  have pl := pitch_last (j := j) (o := o) (by omega)
  have eQ : j.s.Q-2+1 = j.s.Q-1 := by omega
  have qt : date a n₀+j.s.high ≤ t := by
    rw [ht,date_add]
    gcongr
    rw [← hc]
    exact_mod_cast (by omega : highN j.s ≤ D)
  obtain ⟨b₁,vb,bq,Le⟩ := V.prompt G m1v vt Lr (m := j.s.Q-2) (by omega) (by omega) (q₁ := date a n₀) (m1c.trans cn0) qt
    (by rw [data_eq,eQ,pl]; exact ask)
  rw [eQ] at Le
  -- the next-to-last pitch is a held seat, so the bases beside the body are bare
  obtain ⟨s₀,hs₀⟩ : ∃ s₀, s₀ = n₀+highN j.s := ⟨_,rfl⟩
  have bs : b₁ ≤ date a s₀ := by rw [hs₀,date_add,hc]; exact bq
  have seat : ∀ n, s₀ ≤ n → n ≤ n₀+D → seated j (o+2*((j.s.Q:ℤ)*j.s.B)-2*j.s.B) (date a n) := by
    intro n l u
    have l' := bs.trans (date_le.mpr l)
    have u' : date a n ≤ t := by rw [ht]; exact date_le.mpr u
    have h := Le.chain (j.s.Q-2) (by omega) (date a n) l' u'
    have r := (Le.ready (date a n) l' u').high
    rw [eQ,pl,data_eq] at h
    rw [pl,cell] at r
    exact ⟨h.1,h.2.1,r⟩
  obtain ⟨n₂,hn₂⟩ : ∃ n₂, n₂ = s₀+533*(j.s.Q*highN j.s)+highN j.s+warmup j+Window.seekN j := ⟨_,rfl⟩
  have S' := S.upto (n := n₀+D) room
  have E : ∀ z, o < z → z ≤ o+2*((j.s.Q:ℤ)*j.s.B)+j.s.B → ∀ n, n₂ ≤ n → n ≤ n₀+D → bare j z (date a n) := by
    intro z z0 z1 n l u
    rcases lt_or_ge z (o+(j.s.Q:ℤ)*j.s.B) with h|h
    · exact S.bases.left z (by linarith) h n (by omega) (by omega)
    rcases le_or_gt (o+(j.s.Q:ℤ)*j.s.B+j.s.B) z with h'|h'
    · exact S.bases.right z h' (by linarith) n (by omega) (by omega)
    refine (S.bases.clean z h h').bare_beside S.wide (l := (j.s.Q:ℤ)-2) (s := s₀) (e := n₀+D) (by omega) (by omega) ?_ seat (by omega)
      (fun h' k k0 kQ rp l u => turns z h (by assumption) h' k k0 kQ rp (by omega) (by omega)) (by omega) n (by omega) u
    have e : pt j z ((j.s.Q:ℤ)-2) = z+(j.s.Q:ℤ)*j.s.B-2*j.s.B := by unfold pt; ring
    rw [e,abs_lt]
    constructor <;> linarith
  -- the last pitch
  obtain ⟨T₂,hT₂⟩ : ∃ T₂, T₂ = date a (n₂+4*highN j.s) := ⟨_,rfl⟩
  obtain ⟨s,hs⟩ : ∃ s, s = n₂+4*highN j.s+p*highN j.s+highN j.s := ⟨_,rfl⟩
  have ds : T₂+((3*growDelay+1440:ℕ):Time)*j.s.high+j.s.high = date a s := by
    rw [hs,hT₂,date_add a (n₂+4*highN j.s+p*highN j.s),date_add a (n₂+4*highN j.s) (p*highN j.s),Nat.cast_mul p,hc,hp]
  have sD : s+2*highN j.s ≤ n₀+D := by omega
  have offs : ∀ y, o+2*((j.s.Q:ℤ)*j.s.B)-j.s.B ≤ y → y < o+2*((j.s.Q:ℤ)*j.s.B) → ∀ q, T₂ ≤ q → q ≤ t → ¬shielded (j.data y q) := by
    intro y y0 y1 q l u sh
    obtain ⟨i,i0,i1,i2,same⟩ := at_floor (j := j) (a := a) (q := q) (m := n₂+4*highN j.s) (by rw [← hT₂]; exact l)
    have iD : i ≤ n₀+D := date_le.mp (i1.trans (by rw [← ht]; exact u))
    refine soft y y0 y1 i (by omega) (by omega) ?_
    rwa [show j.data y (date a i) = j.data y q by unfold Stage.data; rw [same]]
  have F := S'.fills L cell (T₂ := T₂) (n₂ := n₂) (by omega) lead (m1v.trans vb) ht.le Le E
    (bs.trans (by rw [hT₂]; exact date_le.mpr (by omega))) (by rw [hT₂,date_add,Nat.cast_mul,hc]; norm_num)
    (by rw [ds,ht]; exact date_le.mpr (by omega)) (fun q l u => idle _ (by linarith [B.1,B.2.1,B.2.2]) (by linarith [B.1]) q l u) offs
  -- the chain
  have rk : ∀ q, v ≤ q → q ≤ t → heightAt j o (endIx j.s true) q ≤ stopAt j.s := fun q l u => by
    have := (ready q l u).high
    rw [rp] at this
    exact this
  have vs : ∀ q, s₀ ≤ q → v ≤ date a q := fun q l => vb.trans (bs.trans (date_le.mpr l))
  have C : Clean j (pt j o j.s.Q) a N := S.bases.clean _ le_rfl (by change o+(j.s.Q:ℤ)*j.s.B < _; linarith [B.1])
  obtain ⟨roots,_⟩ := sending_root b rfl flags (dyed_of b) C from₀ to₀ full (n := s) (by omega)
    (by rw [root_height]; exact above _ (cv.le.trans (vs s (by omega))) ((date_le.mpr (by omega)).trans to₀))
  have ch : ∀ q, s ≤ q → q ≤ s+2*highN j.s → limbFull j (pt j o j.s.Q) a true q ∧ limbTouch j (pt j o j.s.Q) a true 0 q := by
    intro q l u
    have qt : date a q ≤ t := by rw [ht]; exact date_le.mpr (by omega)
    refine S.chain L cell (i₀ := m₁) (roots q l (by omega)) (by omega) (by omega) (by omega) (fun m m1 mQ => ?_) Le (bs.trans (date_le.mpr (by omega))) qt
      (by rw [root_height]; exact above _ (cv.le.trans (vs q (by omega))) ((date_le.mpr (by omega)).trans to₀))
      (F _ (by rw [ds]; exact date_le.mpr l) qt).2
    have h1 : (1:ℤ)*j.s.B ≤ (m:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast m1) B.1.le
    have hQ : (m:ℤ)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast mQ) B.1.le
    exact idle _ (by rw [rt]; linarith) (by rw [rt]; linarith [B.1]) _ le_rfl le_self_add
  intro q l u qN
  have eS : stopAt j.s = j.s.U-10200000000*j.s.Q := rfl
  have eL : linkAt j.s = j.s.U-2*j.s.Q := rfl
  have eR : growR j = 2300000000*j.s.Q := rfl
  have big := big_age S.own.fund
  refine S.lasts L cell size (s := s) (n := q) (M := stopAt j.s+growR j) (by omega) (fun i x y => (ch i x y).1) (by omega) (ch s le_rfl (by omega)).2
    (fun i x y => roots i x (by omega)) (fun i x y => ?_) qN q (by omega) le_rfl
  rw [root_height]
  have r := stretch_rise b S.own from₀ to₀ full (end_on j.s true).1 (u := date a s) (q := date a i) (d0 s) (date_le.mpr x)
    ((date_le.mpr (by omega)).trans to₀) (by
      rw [← hc,← Nat.cast_mul,← date_add]
      refine date_le.mpr ?_
      have : growN j*highN j.s = 300000000000*(j.s.Q*highN j.s) := by unfold growN; ring
      omega)
  have := rk (date a s) (vs s (by omega)) (by rw [ht]; exact date_le.mpr (by omega))
  omega

omit flags full in
/-- **If the root has left its growth ages, the arm has too** a little later. -/
theorem passed (big : 200000000000000*j.s.Q ≤ j.s.U) (i0 : 2*highN j.s ≤ i) (m0 : m₀ ≤ i)
    (old : stopAt j.s < heightAt j o (endIx j.s true) (date a i)) {q : ℕ} (l : i+4880*(j.s.Q*highN j.s) ≤ q)
    (u : q ≤ i+5000*(j.s.Q*highN j.s)) (qN : q ≤ N) (y0 : o+(j.s.Q:ℤ)*j.s.B ≤ y) (y1 : y < o+2*((j.s.Q:ℤ)*j.s.B))
    (k : (j.data y (date a q)).kind = .growth true) : stopAt j.s < (j.data y (date a q)).core.val.age.val := by
  have eh : ∀ n, rowAge j o a ((j.s.Q:ℤ)-1) n = heightAt j o (endIx j.s true) (date a n) := fun n => root_row.symm.trans root_height
  obtain ⟨m,m1,mQ,_,sp,on⟩ := S.arm_own y0 y1 (n := q) (by omega) qN (.inr k)
  have h := Ext.arms_past (r := i+3200*(j.s.Q*highN j.s)) (S.land.arms true) big (fun n x y _ => by
    rw [ageAt_root,← eh]
    exact past_root b S.own S.land.arms big from₀ to₀ i0 (by rw [eh]; exact old) x y) m1 mQ (by omega) (by omega) qN on
  unfold Ext.ageAt at h
  rw [sp] at h
  exact h

/-- **Silence after an ask.** Some time after the date n₀ of an ask, for 120X dates, the last pitch hides the next-to-last one, or that one
is past its growth ages. -/
theorem hush (L : Law j.s j.M) (cell : L.cell = j.cell) (big : 200000000000000*j.s.Q ≤ j.s.U)
    (early : ∀ q, lo₁ ≤ q → q ≤ date a (m₀+6*highN j.s+2) → heightAt j o (endIx j.s true) q ≤ growAt j.s)
    (size : N ≤ 5000000000000000*(j.s.Q*lowN j.s))
    (turns : ∀ z, o+(j.s.Q:ℤ)*j.s.B ≤ z → z < o+(j.s.Q:ℤ)*j.s.B+j.s.B → ∀ (h : ℕ) (k : ℤ), 0 ≤ k → k < j.s.Q → ripeAt j z k (date a h) →
      m₀ ≤ h → h ≤ N₁ → turning j z a h)
    (soft : ∀ y, o+2*((j.s.Q:ℤ)*j.s.B)-j.s.B ≤ y → y < o+2*((j.s.Q:ℤ)*j.s.B) → ∀ i, m₀ ≤ i → i ≤ N₁ → ¬shielded (j.data y (date a i)))
    (n0 : m₀ ≤ n₀) (old : N ≤ n₀+earlyN j) (ask : (j.data (o+2*((j.s.Q:ℤ)*j.s.B)-2*j.s.B) (date a n₀)).kind = .growth true)
    (room : n₀+(Window.seekN j+600*(j.s.Q*highN j.s)) ≤ N₁) :
    (∀ q, n₀+(Window.seekN j+5480*(j.s.Q*highN j.s)) ≤ q → q ≤ n₀+(Window.seekN j+5600*(j.s.Q*highN j.s)) → q ≤ N₁ →
      j.M.L.present (j.h (o+2*((j.s.Q:ℤ)*j.s.B)-j.s.B) (date a q))) ∨
    ∀ q, n₀+(Window.seekN j+5480*(j.s.Q*highN j.s)) ≤ q → q ≤ n₀+(Window.seekN j+5600*(j.s.Q*highN j.s)) → q ≤ N₁ →
      (j.data (o+2*((j.s.Q:ℤ)*j.s.B)-2*j.s.B) (date a q)).kind = .growth true →
        stopAt j.s < (j.data (o+2*((j.s.Q:ℤ)*j.s.B)-2*j.s.B) (date a q)).core.val.age.val := by
  have B := wide_body j
  have nn := S.bases.le
  have late := S.late
  have cn : 533*(j.s.Q*highN j.s)+highN j.s+Window.seekN j ≤ Ext.clearN j := by unfold Ext.clearN; omega
  have H := highN_pos j
  have two := (stages j.s).1
  have HX : 210*highN j.s ≤ j.s.Q*highN j.s := Nat.mul_le_mul_right _ two
  rcases le_or_gt (heightAt j o (endIx j.s true) (date a (n₀+(Window.seekN j+600*(j.s.Q*highN j.s))))) (stopAt j.s) with h|h
  · left
    intro q l u qN
    have F := S.filled b flags from₀ to₀ full L cell early size turns soft n0 old ask room h q (by omega) (by omega) qN
    have e : pt j (pt j o j.s.Q) (pit j true j.s.Q) = o+2*((j.s.Q:ℤ)*j.s.B)-j.s.B := by
      rw [limb_pos,rootAt_eq]; ring
    have k := (F.arms j.s.Q (by omega) le_rfl).1
    have lv : liveAt j (pt j o j.s.Q) (pit j true j.s.Q) (date a q) := by
      unfold liveAt
      rw [show (j.A.F (j.A.h (pt j (pt j o j.s.Q) (pit j true j.s.Q)) (date a q))).kind = .growth true from k]
      exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩
    have h := live_present lv
    rwa [e] at h
  · right
    intro q l u qN
    exact S.passed b from₀ to₀ big (by omega) (by omega) h (by omega) (by omega) (by omega) (by linarith [B.1,B.2.1,B.2.2]) (by linarith [B.1])

end Rivalsite
end
end Gacs.Paper.SteadyBirth
