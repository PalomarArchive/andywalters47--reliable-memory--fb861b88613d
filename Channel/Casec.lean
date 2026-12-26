module

public import Channel.Noflag
public import Chan.Shortarm
public import Chan.Fitroot

/-! §21.4, case C. **Without the growth flag on both sides the row e fills the short gap by its channel arm**, soon after its turn. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {e r y : ℤ} {a N n m i t w₀ K n₂ s rr : ℕ} {lo lo' : Time}

/-- An arm cell in the gap, as a cell of the right arm of e. -/
theorem Gap.on_left (G : Gap j e r a N) (y0 : e+(j.s.Q:ℤ)*j.s.B ≤ y) (y1 : y < r) (late : Ext.clearN j ≤ i) (iN : i ≤ N)
    (w : Ext.wing j y true (date a i)) : ∃ c : ℕ, Ext.spot j (endOf j e true) true (c:ℤ) = y ∧ Ext.onAt j (endOf j e true) true a c i := by
  obtain ⟨m,m0,mQ,ym,ad⟩ := G.arm_left y0 y1 late iN w
  have rn : (((m+1).toNat:ℕ):ℤ) = m+1 := Int.toNat_of_nonneg (by omega)
  have sp : Ext.spot j (endOf j e true) true (((m+1).toNat:ℕ):ℤ) = y := by
    rw [ym,rn]
    show pt j (pt j e ((j.s.Q:ℤ)-1)) (1*(m+1)) = _
    unfold pt; ring
  refine ⟨_,sp,?_⟩
  unfold Ext.onAt
  rw [sp,ad,rn]
  refine ⟨w,?_⟩
  unfold away
  simp only [ite_true]
  ring

theorem Gap.on_right (G : Gap j e r a N) (y0 : e+(j.s.Q:ℤ)*j.s.B ≤ y) (y1 : y < r) (late : Ext.clearN j ≤ i) (iN : i ≤ N)
    (w : Ext.wing j y false (date a i)) : ∃ c : ℕ, Ext.spot j (endOf j r false) false (c:ℤ) = y ∧ Ext.onAt j (endOf j r false) false a c i := by
  obtain ⟨m,m0,mQ,ym,ad⟩ := G.arm_right y0 y1 late iN w
  have rn : (((j.s.Q-m).toNat:ℕ):ℤ) = j.s.Q-m := Int.toNat_of_nonneg (by omega)
  have sp : Ext.spot j (endOf j r false) false (((j.s.Q-m).toNat:ℕ):ℤ) = y := by
    rw [ym,rn]
    show pt j (pt j r 0) (-1*(j.s.Q-m)) = _
    unfold pt; ring
  refine ⟨_,sp,?_⟩
  unfold Ext.onAt
  rw [sp,ad,rn]
  refine ⟨w,?_⟩
  unfold away
  simp only [Bool.false_eq_true,ite_false]
  ring

theorem endAddr_true : endAddr j.s true = (j.s.Q:ℤ)-1 := by simp [endAddr]

/-- **Case C.** m is a little before a bald date of e at a high age, i the next young date of e, t the turn of its end cell; n₂ is a bald date of r. -/
theorem gap_channel (L : Law j.s j.M) (cell : L.cell = j.cell) (G : Gap j e r a N) (E : Upstand j e lo a w₀ N) (R : Upstand j r lo' a w₀ N)
    (inside : e+(j.s.Q:ℤ)*j.s.B+(K:ℤ)*j.s.B ≤ r) (full : r < e+(j.s.Q:ℤ)*j.s.B+((K:ℤ)+1)*j.s.B)
    (h : w₀+2818*highN j.s ≤ m) (none : ∀ q, m+3*highN j.s ≤ q → q ≤ m+4*highN j.s → ∀ c, ¬Ext.onAt j (endOf j e true) true a c q)
    (y : young j e a i) (ti : t ≤ i) (old : ∀ q, m ≤ q → q < t → j.s.compute < rowAge j e a (endAddr j.s true) q)
    (zero : rowAge j e a (endAddr j.s true) t = 0)
    (rU : rr ≤ j.s.compute) (soon : n ≤ t+rr*lowN j.s) (cU : 2*j.s.Q+j.s.compute+4 < j.s.U) (nN : n ≤ N)
    (n₂1 : highN j.s ≤ n₂) (n₂s : n₂ ≤ s) (bald₂ : ∀ c, ¬Ext.onAt j (endOf j r false) false a c n₂)
    (ms : m+3*highN j.s ≤ s) (cl : Ext.clearN j ≤ s+bareN j) (st : s+bareN j+6*highN j.s ≤ t)
    (flagE : ∀ q, m ≤ q → q ≤ n → ¬ripeFlag j e a true q) (flagR : ∀ q, s ≤ q → q ≤ n → ¬ripeFlag j r a false q)
    (room : date a (i+(1550*j.s.Q+1302)*highN j.s)+((K+2:ℕ):Time)*pace j.M 1 ≤ date a n) :
    ∃ b, b ≤ date a (i+(1550*j.s.Q+1302)*highN j.s)+((K+1:ℕ):Time)*pace j.M 1 ∧ ∀ q, b ≤ q → q ≤ date a n → ∀ k, k < K →
      j.M.L.present (j.h (rootAt j e+((k+1:ℕ):ℤ)*j.s.B) q) ∧ (j.data (rootAt j e+((k+1:ℕ):ℤ)*j.s.B) q).kind = .channel true ∧
        siblings (j.data (rootAt j e+((k+1:ℕ):ℤ)*j.s.B) q).core.val (j.data (rootAt j e+(k:ℤ)*j.s.B) q).core.val false := by
  have B0 : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have H := highN_pos j
  have hc : ((highN j.s:ℕ):Time) = j.s.high := high_cast j.s
  have LL := E.late
  have ap := G.apart
  have q210 := (stages j.s).1
  have QB : 210*(j.s.B:ℤ) ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast q210) B0.le
  have two := two_le j
  have rt := rootAt_eq (j := j) (o := e)
  have rp := rootAt_place (j := j) (o := e)
  obtain ⟨on,_,en⟩ := end_on j.s true
  have roomN : i+(1550*j.s.Q+1302)*highN j.s ≤ n := date_le.mp (le_self_add.trans room)
  have iN : i ≤ N := by omega
  -- the first wish
  obtain ⟨v,tv,vi,before,ready,word⟩ := E.first_channel (b := true) (m := m) (t := t) (i := i) (n := n) h (by omega) ti y
    (fun q x x' => by rw [en]; exact old q x x') (by rw [en]; exact zero) (r := rr) rU soon cU roomN nN
  have dm : date a (m+3*highN j.s) = date a m+3*j.s.high := by rw [date_add,Nat.cast_mul,hc]; push_cast; rfl
  -- e stays bald up to the first wish
  have p0 : Ext.spot j (endOf j e true) true ((0:ℕ):ℤ) = pt j e (endAddr j.s true) := low_spot
  have pl : Nineteen.place j.s e (endIx j.s true) = pt j e (endAddr j.s true) := by rw [pt_place,en]
  have bald : ∀ q, m+3*highN j.s ≤ q → q ≤ t-1 → ∀ c, ¬Ext.onAt j (endOf j e true) true a c q :=
    stays_bald (fun k kQ => E.A true k kQ) (by omega) (fun q x x' => none q x (by omega)) (fun q x x' w => by
      rw [p0] at w
      rcases w with w|w
      · refine before (date a q) (by rw [← dm]; exact date_le.mpr x) ((date_lt.mpr (by omega)).trans_le tv) ?_
        rw [pl]
        exact (raw_wish (d := j.data (pt j e (endAddr j.s true)) (date a q)) (D := true) (.inl w)).trans w
      · exact E.no_growth_wish (m := m) (by omega) (by omega) (by omega) (fun q' z z' => flagE q' z (by omega)) w)
  -- the settled part
  obtain ⟨m₀,hm₀⟩ : ∃ m₀, m₀ = s+bareN j := ⟨_,rfl⟩
  obtain ⟨m₁,hm₁⟩ : ∃ m₁, m₁ = m₀+4*highN j.s := ⟨_,rfl⟩
  have d0 : ∀ i, date a 0 ≤ date a i := fun i => date_le.mpr (Nat.zero_le i)
  have m1v : date a m₁ ≤ v := (date_le.mpr (by omega)).trans tv
  have RR := E.run (m := m) (n := n) (by omega) nN
  have mm : ∀ {q}, date a m₁ ≤ q → date a m ≤ q := fun h => (date_le.mpr (by omega)).trans h
  obtain ⟨b,vb,bv,arm⟩ := Chan.short_arm L cell G inside (m₀ := m₀) (m₁ := m₁) (n := n) (by omega) (by omega) nN
    (by
      have : j.M.P.upper = j.s.high := rfl
      rw [this]
      exact lt_of_le_of_lt le_add_self (E.l.trans_le (d0 m₀)))
    (fun y y0 y1 q x x' b gr => by
      cases b
      · obtain ⟨c,sp,on'⟩ := G.on_right y0 (by linarith) (i := q) (by omega) (by omega) (.inr gr)
        exact R.no_growth_flag n₂s n₂1 bald₂ (by omega) (by omega) (fun q' z z' => flagR q' z (by omega)) c on' (by rw [sp]; exact gr)
      · obtain ⟨c,sp,on'⟩ := G.on_left y0 (by linarith) (i := q) (by omega) (by omega) (.inr gr)
        exact E.no_growth_flag (n₀ := m+3*highN j.s) (s := s) ms (by omega) (none _ le_rfl (by omega)) (by omega) (by omega)
          (fun q' z z' => flagE q' (by omega) (by omega)) c on' (by rw [sp]; exact gr))
    (fun y y0 y1 q l u on' => by
      obtain ⟨x,x'⟩ := G.east_quiet R L cell full (m := m₀) (n := n) (by omega) nN y0 y1 inside l u on'
      refine ⟨x,fun g => ?_⟩
      obtain ⟨q',z,z',_,f⟩ := x' g
      exact flagR q' (by omega) z' f)
    (fun k k1 kK q l u ch => by
      have u' : q ≤ date a (m₁+highN j.s) := by rw [date_add,hc]; exact u
      obtain ⟨q',i0,i1,_,eq⟩ := at_date l u'
      rw [show j.data (rootAt j e+k*j.s.B) q = j.data (rootAt j e+k*j.s.B) (date a q') by unfold Stage.data; rw [eq]] at ch
      have k1' : (1:ℤ)*j.s.B ≤ (k:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast k1) B0.le
      have kQ' : (k:ℤ)*j.s.B ≤ (K:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast kK) B0.le
      obtain ⟨c,_,on'⟩ := G.on_left (by rw [rt]; linarith) (by rw [rt]; linarith) (i := q') (by omega) (by omega) (.inl ch)
      exact bald q' (by omega) (by omega) c on')
    m1v
    (fun q l u => by rw [rp]; exact before q (le_trans (by rw [← dm]; exact date_le.mpr (by omega)) l) u)
    (fun q l u => by rw [rp]; exact ready q l u) word
    (fun q l u on' => by
      have g : guard j.M j.h (rootAt j e+j.s.B) q true :=
        ((G.clean _ (by rw [rt]; linarith) (by rw [rt]; linarith)).site0.tests _ (.inl rfl) q
          ((d0 m₁).trans ((m1v.trans l).trans le_self_add)) (u.trans (date_le.mpr nN))).2
      have h' := RR.fits true (mm (m1v.trans l)) u (y := rootAt j e+j.s.B) (by
        rw [← rp]
        unfold giver Ten.shift
        simp only [Bool.not_true,Bool.false_eq_true,ite_false]
        exact add_sub_cancel_right _ _) g on'
      have e' : L.look j.h (rootAt j e+j.s.B) q =
          j.take (ports j.M.L (Ten.neighborhood j.M.L j.M.B (atTime j.h q) (rootAt j e+j.s.B))) := by
        unfold Law.look; rw [cell]; rfl
      rw [e']; exact h')
    (fun q l u => by
      obtain ⟨q',i0,i1,_,eq⟩ := at_date (m1v.trans l) u
      rw [show j.data (rootAt j e) q = j.data (rootAt j e) (date a q') by unfold Stage.data; rw [eq]]
      exact E.cold (by omega) (by omega) ((j.s.Q:ℤ)-1) (by omega) (by omega))
    ((add_le_add vi le_rfl).trans room)
  exact ⟨b,bv.trans (add_le_add vi le_rfl),arm⟩

end
end Gacs.Paper.SteadyBirth
