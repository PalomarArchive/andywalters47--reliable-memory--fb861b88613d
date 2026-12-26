module

public import Cont.Rollover

/-! **A high row at a longer distance from the end.** `Mine.Tallrow`, `Mine.Crossing` and `Mine.Rollover` again: high means in the last M
ages, for any M from 14·10⁹·Q on, in the place of the last 1403·Q. The time is 132 upper dwells for each of the M ages. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m : ℕ} {m₀ T M : ℕ}

/-- A whole row, not frozen, whose pitches are low (age ≤ Q) or high (the last M ages). -/
structure Tallm (j : Stage p d) (z : ℤ) (a m₀ N M : ℕ) : Prop where
  far : 14000000000*j.s.Q ≤ M
  room : M+10*j.s.Q < j.s.U
  above : j.s.compute+M+271*j.s.Q < j.s.U
  row : ∀ i, m₀ ≤ i → i ≤ N → whole j z a i
  cold : ∀ i, m₀ ≤ i → i ≤ N → ∀ k : ℤ, 0 ≤ k → k < j.s.Q → (j.A.F (j.A.h (pt j z k) (date a i))).frozen.val = 0
  split : ∀ i, m₀ ≤ i → i ≤ N → ∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z a k i ≤ j.s.Q ∨ j.s.U ≤ rowAge j z a k i+M

theorem grow_place (F : funded j.s) : growAt j.s+13200000000*j.s.Q = j.s.U := by
  have f := F.fit
  have e1 : expandAges = 3000000000 := rfl
  have e2 : shrinkAges = 10200000000 := rfl
  rw [e1,e2] at f
  have g1 : growAt j.s = stopAt j.s-3000000000*j.s.Q := rfl
  have g2 : stopAt j.s = j.s.U-10200000000*j.s.Q := rfl
  omega

/-- After the arms of the last period are gone, an arm cell past the first window is past the gap. -/
theorem arm_past {o : ℤ} {D : Bool} (sites : ∀ k : ℕ, k ≤ j.s.Q+1 → Ext.Site j (Ext.spot j o D (k:ℤ)) a N) (late : j.s.Q*(266*highN j.s) ≤ n)
    (nN : n ≤ N) (h : Ext.onAt j o D a m n) (past : j.s.compute+268*j.s.Q < Ext.ageAt j o D a m n) :
    growAt j.s-j.s.Q < Ext.ageAt j o D a m n := by
  by_contra! low
  have F := (sites 0 (Nat.zero_le _)).fund
  have r := Ext.room F
  have g := grow_place F
  have q := (stages j.s).1
  have w := Ext.worn sites (by omega) j.s.Q m n nN late h past (by omega)
  have := (Ext.wing_far h.1).1
  have := h.2
  omega

/-- The dates in which a high row comes to the last age. -/
def topM (j : Stage p d) (M : ℕ) : ℕ := (132*M+737*j.s.Q+2)*highN j.s

/-- The dates in which a high row begins its new period. -/
def passM (j : Stage p d) (M : ℕ) : ℕ := topM j M+(j.s.Q+1)*(136*highN j.s)

theorem Tallm.step (T : Tallm j z a m₀ N M) (W : Window j z a N) (early : highN j.s ≤ m₀) {i : ℕ} (mi : m₀ ≤ i) (iN : i+1 ≤ N)
    (k0 : 0 ≤ k) (kQ : k < j.s.Q) :
    (rowAge j z a k i ≤ j.s.Q → rowAge j z a k (i+1) ≤ j.s.Q) ∧ virt j z a k i ≤ virt j z a k (i+1) := by
  have B := big_age W.fund
  have Bm := T.room
  have Bf := T.far
  have st := W.age_walk (k := k) (n := i) (by omega) iN k0 kQ (whole.claims (T.row i mi (by omega)) k0 kQ)
    (whole.claims (T.row (i+1) (by omega) iN) k0 kQ) (T.cold i mi (by omega) k k0 kQ)
  have s0 := T.split i mi (by omega) k k0 kQ
  have s1 := T.split (i+1) (by omega) iN k k0 kQ
  have t0 : rowAge j z a k i < j.s.U := (j.A.F (j.A.h (pt j z k) (date a i))).age.isLt
  have t1 : rowAge j z a k (i+1) < j.s.U := (j.A.F (j.A.h (pt j z k) (date a (i+1)))).age.isLt
  have two := two_le j
  unfold virt
  refine ⟨fun h => by omega,?_⟩
  split_ifs <;> omega

theorem Tallm.mono (T : Tallm j z a m₀ N M) (W : Window j z a N) (early : highN j.s ≤ m₀) {i i' : ℕ} (mi : m₀ ≤ i) (ii : i ≤ i')
    (iN : i' ≤ N) (k0 : 0 ≤ k) (kQ : k < j.s.Q) : virt j z a k i ≤ virt j z a k i' := by
  induction i', ii using Nat.le_induction with
  | base => exact le_rfl
  | succ n ii ih => exact (ih (by omega)).trans (T.step W early (by omega) iN k0 kQ).2

/-- A high pitch below the last age has only high neighbours. -/
theorem Tallm.beside (T : Tallm j z a m₀ N M) (F : funded j.s) {i : ℕ} (mi : m₀ ≤ i) (iN : i ≤ N) (k0 : 0 ≤ k) (kQ : k+1 < j.s.Q) :
    (j.s.Q < rowAge j z a k i → rowAge j z a k i+1 < j.s.U → j.s.Q < rowAge j z a (k+1) i) ∧
      (j.s.Q < rowAge j z a (k+1) i → rowAge j z a (k+1) i+1 < j.s.U → j.s.Q < rowAge j z a k i) := by
  have B := big_age F
  have Bm := T.room
  have Bf := T.far
  have st := pair_ages (T.row i mi iN k k0 (by omega))
  have s0 := T.split i mi iN k k0 (by omega)
  have s1 := T.split i mi iN (k+1) (by omega) kQ
  have two := two_le j
  unfold stepIn at st
  rcases lt_or_ge k (center j.s) with h|h
  · have := st.1 h
    refine ⟨fun a b => ?_,fun a b => ?_⟩ <;> omega
  · have := st.2 h
    refine ⟨fun a b => ?_,fun a b => ?_⟩ <;> omega

/-- From one upper dwell after the start on, a pitch of a high row below the last age has at most 132 calls left. -/
theorem Tallm.fresh (T : Tallm j z a m₀ N M) (W : Window j z a N) (early : highN j.s ≤ m₀) {k i : ℕ} (kQ : k < j.s.Q)
    (mi : m₀+highN j.s ≤ i) (iN : i ≤ N) (low : virt j z a (k:ℤ) i+1 < j.s.U) : rowLeft j z a (k:ℤ) i ≤ 132 := by
  refine W.counter_fresh (by omega) (by omega) (by omega) iN fun i' x y => ?_
  have m := T.mono W early (i := i') (i' := i) (k := (k:ℤ)) (by omega) y iN (by omega) (by omega)
  have r : rowAge j z a (k:ℤ) i' < j.s.U-1 := by
    unfold virt at m low
    split_ifs at m low <;> omega
  exact ⟨whole.claims (T.row i' (by omega) (by omega)) (by omega) (by omega),T.cold i' (by omega) (by omega) k (by omega) (by omega),.inr r⟩

/-- **The joint clock of a high row and its arms.** -/
theorem Tallm.clocked (T : Tallm j z a m₀ N M) (W : Window j z a N) (early : highN j.s ≤ m₀) (late : j.s.Q*(266*highN j.s) ≤ m₀) (mN : m₀ ≤ N)
    (fresh : ∀ k : ℕ, k < j.s.Q → ∀ i, m₀ ≤ i → i ≤ N → virt j z a (k:ℤ) i+1 < j.s.U → rowLeft j z a (k:ℤ) i ≤ 132)
    (sites : armSites j z a N) :
    Kept132 (highN j.s) j.s.Q (j.s.Q/2) j.s.U (N-m₀) (fun k n => virt j z a (k:ℤ) (m₀+n))
      (fun k n => ∀ dir, Ext.looseAt j (pt j z (k:ℤ)) (date a (m₀+n)) dir)
      (fun b m n => Ext.aboveAt j (endOf j z b) b (growAt j.s-j.s.Q) a m (m₀+n))
      (fun b m n => if m = 0 then virt j z a ((if b then j.s.Q-1 else 0 : ℕ):ℤ) (m₀+n) else Ext.ageAt j (endOf j z b) b a m (m₀+n))
      (fun _ _ => False) := by
  have two := two_le j
  have B := big_age W.fund
  have Bm := T.room
  have Bf := T.far
  have Bg := T.above
  have ends : ∀ b, ∀ n, Ext.ageAt j (endOf j z b) b a 0 n = rowAge j z a ((if b then j.s.Q-1 else 0 : ℕ):ℤ) n := fun b n => by
    have e : Ext.spot j (endOf j z b) b ((0:ℕ):ℤ) = pt j z ((if b then j.s.Q-1 else 0 : ℕ):ℤ) := by
      unfold Ext.spot endOf pt
      cases b
      · simp
      · simp only [ite_true]
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
    unfold Ext.ageAt
    rw [e]
    rfl
  have top : ∀ (k : ℤ) n, rowAge j z a k n < j.s.U := fun k n => (j.A.F (j.A.h (pt j z k) (date a n))).age.isLt
  -- a virtual age below the last one is the age
  have real : ∀ (k : ℤ) n, virt j z a k n+1 < j.s.U → j.s.Q < rowAge j z a k n ∧ virt j z a k n = rowAge j z a k n := fun k n h => by
    unfold virt at h ⊢
    split_ifs at h ⊢ with q
    · omega
    · exact ⟨by omega,rfl⟩
  refine ⟨fun k b c kQ bc cN => ?_,fun k b c kQ bc cN same low => ?_,fun k i kQ iN low right left a0 a1 _ _ dir => ?_,
    fun _ _ _ h => h.elim,fun b S SN => ?_,fun b n nN => rfl⟩
  · exact T.mono W early (by omega) (by omega) (by omega) (by omega) (by omega)
  · have hc := real k (m₀+c) low
    have all : ∀ i, m₀+b ≤ i → i ≤ m₀+c → virt j z a (k:ℤ) i = virt j z a (k:ℤ) (m₀+c) := fun i x y =>
      le_antisymm (T.mono W early (by omega) y (by omega) (by omega) (by omega))
        (same.le.trans (T.mono W early (by omega) x (by omega) (by omega) (by omega)))
    have L : Mem1 j z a (k:ℤ) (m₀+b) (m₀+c) := fun i x y => by
      have hi := real k i (by rw [all i x y]; exact low)
      have := all i x y
      refine ⟨whole.claims (T.row i (by omega) (by omega)) (by omega) (by omega),T.cold i (by omega) (by omega) k (by omega) (by omega),.inr ?_⟩
      change rowAge j z a (k:ℤ) i < j.s.U-1
      omega
    have hb := real k (m₀+b) (by rw [all (m₀+b) le_rfl (by omega)]; exact low)
    obtain ⟨i,il,_,ic,dir,nl⟩ := (W.trunc (N' := m₀+c) (by omega)).one_stall L (by omega) (k := (k:ℤ)) (m := m₀+b) (n := m₀+c) (by omega) (by omega)
      le_rfl (by omega) le_rfl (by rw [← hb.2,← hc.2]; exact same) (by rw [← hc.2]; exact low)
      (fresh k kQ (m₀+b) (by omega) (by omega) (by rw [all (m₀+b) le_rfl (by omega)]; exact low))
    exact ⟨i-m₀,by omega,by omega,fun h => nl (by have := h dir; rwa [Nat.add_sub_cancel' (by omega)] at this)⟩
  · have hi := real k (m₀+i) low
    have c0 := whole.claims (T.row (m₀+i) (by omega) (by omega)) (k := (k:ℤ)) (by omega) (by omega)
    have cap := T.split (m₀+i) (by omega) (by omega) k (by omega) (by omega)
    have low' : rowAge j z a (k:ℤ) (m₀+i)+1 < j.s.U := by rw [← hi.2]; exact low
    refine row_free_high c0 (by omega) kQ low' (fun kq => ?_) (fun k1 => ?_) (fun k0 => ?_) (fun k1 => ?_) dir
    · have r := right kq
      have nb := (T.beside W.fund (i := m₀+i) (k := (k:ℤ)) (by omega) (by omega) (by omega) (by omega)).1 hi.1 low'
      have e := virt_high (j := j) (z := z) (a := a) (n := m₀+i) (k := ((k+1:ℕ):ℤ)) (by push_cast; exact nb)
      rw [hi.2,e] at r
      exact r
    · have r := left k1
      have e0 : ((k-1:ℕ):ℤ)+1 = (k:ℤ) := by omega
      have nb := (T.beside W.fund (i := m₀+i) (k := ((k-1:ℕ):ℤ)) (by omega) (by omega) (by omega) (by omega)).2
        (by rw [e0]; exact hi.1) (by rw [e0]; exact low')
      rw [hi.2,virt_high nb] at r
      exact r
    · refine end_loose_high (b := false) c0 (by simp [k0]) low' (by change 0 < rowAge j z a (k:ℤ) (m₀+i); omega) ?_
      have e : pt j z (k:ℤ) = endOf j z false := by unfold endOf; simp [k0]
      have key : Ext.onAt j (pt j z (k:ℤ)) false a 1 (m₀+i) → rowAge j z a (k:ℤ) (m₀+i) ≤ Ext.ageAt j (pt j z (k:ℤ)) false a 1 (m₀+i)+1 →
          rowAge j z a (k:ℤ) (m₀+i) ≤ Ext.ageAt j (pt j z (k:ℤ)) false a 1 (m₀+i) := fun on le => by
        rw [e] at on le ⊢
        have := a0 k0 ⟨on,arm_past (sites false) (by omega) (by omega) on (by omega)⟩
        rw [hi.2,ite_eq_right one_ne_zero] at this
        exact this
      exact key
    · refine end_loose_high (b := true) c0 (by simp only [ite_true]; omega) low' (by change 0 < rowAge j z a (k:ℤ) (m₀+i); omega) ?_
      have e : pt j z (k:ℤ) = endOf j z true := by unfold endOf; simp only [ite_true]; congr 1; omega
      have key : Ext.onAt j (pt j z (k:ℤ)) true a 1 (m₀+i) → rowAge j z a (k:ℤ) (m₀+i) ≤ Ext.ageAt j (pt j z (k:ℤ)) true a 1 (m₀+i)+1 →
          rowAge j z a (k:ℤ) (m₀+i) ≤ Ext.ageAt j (pt j z (k:ℤ)) true a 1 (m₀+i) := fun on le => by
        rw [e] at on le ⊢
        have := a1 k1 ⟨on,arm_past (sites true) (by omega) (by omega) on (by omega)⟩
        rw [hi.2,ite_eq_right one_ne_zero] at this
        exact this
      exact key
  · have C := Ext.strip_high (D := b) (o := endOf j z b) (a := a+(m₀+S)) (N := N-(m₀+S)) (g := growAt j.s-j.s.Q) (by omega)
      (fun k kQ => (sites b k kQ).shift (by omega)) (fun m n nN on => by
        have e : date (a+(m₀+S)) n = date a (m₀+S+n) := Ext.shift_date _ _ _
        have on' : Ext.onAt j (endOf j z b) b a m (m₀+S+n) := by unfold Ext.onAt at on ⊢; rwa [e] at on
        have := Ext.gap_empty (n := m₀+S+n) (sites b) (by omega) (by omega) on'
        unfold Ext.ageAt at this ⊢
        rwa [e])
    rw [show N-m₀-S = N-(m₀+S) by omega]
    have e2 : ∀ m n, Ext.ageAt j (endOf j z b) b a m (m₀+(S+n)) = Ext.ageAt j (endOf j z b) b (a+(m₀+S)) m n := fun m n => by
      unfold Ext.ageAt
      rw [Ext.shift_date,Nat.add_assoc]
    have e1 : (fun m n => Ext.aboveAt j (endOf j z b) b (growAt j.s-j.s.Q) a m (m₀+(S+n))) =
        Ext.aboveAt j (endOf j z b) b (growAt j.s-j.s.Q) (a+(m₀+S)) := by
      funext m n
      unfold Ext.aboveAt Ext.onAt
      rw [e2,Ext.shift_date,Nat.add_assoc]
    rw [e1]
    refine ⟨_,_,_,_,C.recap (fun m n m1 => ?_) (fun n r => ?_)⟩
    · rw [ite_eq_right (by omega),e2]
    · have q := r.2
      rw [← e2,ends] at q
      rw [ite_eq_left rfl,virt_high q,← e2,ends]

/-- **Every pitch of a high row comes to the last age, or has crossed it.** -/
theorem Tallm.top (T : Tallm j z a m₀ N M) (W : Window j z a N) (early : highN j.s ≤ m₀) (late : j.s.Q*(266*highN j.s) ≤ m₀) (mN : m₀ ≤ N)
    (sites : armSites j z a N) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (ln : m₀+topM j M ≤ n) (nN : n ≤ N) :
    rowAge j z a k n ≤ j.s.Q ∨ rowAge j z a k n+1 = j.s.U := by
  have B := big_age W.fund
  have Bm := T.room
  have Bf := T.far
  have two := two_le j
  have H1 : highN j.s ≤ j.s.Q*highN j.s := Nat.le_mul_of_pos_left _ (by omega)
  have _ := mN
  have eT : topM j M = (132*M+736*j.s.Q+2)*highN j.s+j.s.Q*highN j.s := by unfold topM; ring
  have T' : Tallm j z a (m₀+highN j.s) N M := ⟨T.far,T.room,T.above,fun i h => T.row i (by omega),fun i h => T.cold i (by omega),fun i h => T.split i (by omega)⟩
  have R := T'.clocked W (by omega) (by omega) (by omega) (fun k kQ i x y lo => T.fresh W early kQ x y lo) sites
  obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le k0
  have virt_base : ∀ (k : ℕ) n, k < j.s.Q → n ≤ N-(m₀+highN j.s) → j.s.U-M ≤ virt j z a (k:ℤ) (m₀+highN j.s+n) := fun k n kQ nN => by
    have := T.split (m₀+highN j.s+n) (by omega) (by omega) k (by omega) (by omega)
    unfold virt
    split_ifs <;> omega
  have key := R.climbs (B0 := j.s.U-M) (by omega) (by omega) virt_base (fun b m n nN on => by
    by_cases m0 : m = 0
    · rw [ite_eq_left m0]; exact virt_base _ n (by cases b <;> simp only [ite_true,ite_false,Bool.false_eq_true] <;> omega) nN
    · rw [ite_eq_right m0]; have := on.2; have := grow_place W.fund; omega) (M-1) (by omega) k (by omega) (n-(m₀+highN j.s)) (by
      have : (132*(M-1)+66*gap (j.s.Q/2) k+Kept132.slack j.s.Q (M-1))*highN j.s ≤
          (132*M+736*j.s.Q+2)*highN j.s :=
        Nat.mul_le_mul_right _ (by
          have g1 : gap (j.s.Q/2) k ≤ j.s.Q := by unfold gap; omega
          have g2 := min_le_right (M-1-1) j.s.Q
          unfold Kept132.slack
          omega)
      omega) (by omega)
  rw [show m₀+highN j.s+(n-(m₀+highN j.s)) = n by omega] at key
  have t : rowAge j z a (k:ℤ) n < j.s.U := (j.A.F (j.A.h (pt j z k) (date a n))).age.isLt
  unfold virt at key
  split_ifs at key with q
  · exact .inl q
  · right; omega

/-- **One pitch crosses.** If the inner neighbour has begun its new period, the pitch does so within 137 upper dwells. -/
theorem Tallm.crosses (H : Tallm j z a m₀ N M) (W : Window j z a N) (top : ∀ i, m₀ ≤ i → i ≤ N → topped j z a i)
    (k0 : 0 ≤ k) (kQ : k < j.s.Q) (mm : m₀ ≤ m)
    (inner : ∀ i, m ≤ i → i ≤ N → (k < center j.s → rowAge j z a (k+1) i ≤ j.s.Q) ∧ (center j.s < k → rowAge j z a (k-1) i ≤ j.s.Q))
    (mn : m+136*highN j.s ≤ n) (nN : n ≤ N) : rowAge j z a k n ≤ j.s.Q := by
  have two := two_le j
  have B := big_age W.fund
  have Bm := H.room
  have Bf := H.far
  have ec : center j.s = ((j.s.Q/2:ℕ):ℤ) := by unfold center; omega
  have z0 := W.served_at k0 kQ lastWork lastWork_le (by omega : m+(135+1)*highN j.s ≤ n) nN
    (fun i mi iN => (whole.claims (H.row i (by omega) (by omega)) k0 kQ).1) (by
    intro i mi iN b lb bn s y f
    have w := H.row i (by omega) (by omega)
    have c0 := w.claims k0 kQ
    have mem : (j.inputAt (pt j z k) b).center.2.kind = .member := by
      change (j.A.F (j.A.h (pt j z k) b)).kind = _
      rw [s]; exact c0.1
    have cold : (cells (j.inputAt (pt j z k) b)).center.frozen.val = 0 := by
      change (j.A.F (j.A.h (pt j z k) b)).frozen.val = 0
      rw [s]; exact H.cold i (by omega) (by omega) k k0 kQ
    have age : (cells (j.inputAt (pt j z k) b)).center.age.val = rowAge j z a k i := by
      change (j.A.F (j.A.h (pt j z k) b)).age.val = _
      rw [s]; rfl
    have e : j.data (pt j z k) (date a i) = (j.inputAt (pt j z k) b).center.2 := (congrArg (fun q => (j.cell q).2) (s _)).symm
    have ti := top i (by omega) (by omega)
    have eU : (p.lev j.n).U = j.s.U := rfl
    have eU' : (atLevel p.base j.n).U = j.s.U := rfl
    rcases ti k k0 kQ with low|high
    · left
      refine ite_eq_right (fun h => ?_)
      have below : (cells (j.inputAt (pt j z k) b)).center.age.val < j.s.U-1 := by omega
      have st := (calm_owed f mem h.1 cold (.inr below)).1
      have a1 : y.core.val.age.val = (cells (j.inputAt (pt j z k) b)).center.age.val ∨
        y.core.val.age.val = (cells (j.inputAt (pt j z k) b)).center.age.val+1 := st
      have := h.2
      omega
    rw [e]
    -- every member sibling accepts the cut
    have acc : ∀ D, (j.inputAt (pt j z k) b).adjacent D → ((cells (j.inputAt (pt j z k) b)).side D).kind = .member →
        siblings (cells (j.inputAt (pt j z k) b)).center ((cells (j.inputAt (pt j z k) b)).side D) D →
        acceptsCut (cells (j.inputAt (pt j z k) b)).center ((cells (j.inputAt (pt j z k) b)).side D) := by
      intro D adj my link
      obtain ⟨ck,cy,y0,yQ,ya⟩ := read_side s w k0 kQ adj my link
      have ty := ti (k+sign D) y0 yQ
      have inn := inner i mi (by omega)
      unfold acceptsCut Thirteen.ahead centerDist
      rw [ck,cy,ya,show center (p.lev j.n) = center j.s from rfl]
      have h1 := abs_cases (k-center j.s)
      have h2 := abs_cases (k+sign D-center j.s)
      cases D
      · simp only [sign,Bool.false_eq_true,ite_false] at *
        have pr := pair_ages (w (k-1) (by omega) (by omega))
        rw [sub_add_cancel] at pr
        rw [← sub_eq_add_neg] at *
        unfold stepIn at pr
        have eV : (p.lev j.n).U = j.s.U := rfl
        rcases lt_or_ge (center j.s) k with h|h
        · have := inn.2 h
          have := pr.2 (by omega)
          left
          constructor <;> omega
        · have := pr.1 (by omega)
          right
          constructor <;> omega
      · simp only [sign,ite_true] at *
        have pr := pair_ages (w k (by omega) (by omega))
        unfold stepIn at pr
        have eV : (p.lev j.n).U = j.s.U := rfl
        rcases lt_or_ge k (center j.s) with h|h
        · have := inn.1 h
          have := pr.1 h
          left
          constructor <;> omega
        · have := pr.2 h
          right
          constructor <;> omega
    have high' : (cells (j.inputAt (pt j z k) b)).center.age.val = j.s.U-1 := by omega
    refine last_work f mem high' cold (fun _ => ?_) (fun _ _ => acc)
    by_cases mid : (cells (j.inputAt (pt j z k) b)).center.addr.val = center j.s
    · exact .inr mid
    left
    by_contra held
    have rs : resident j.r j.h z ⟨pt j z k,b⟩ := by
      have h0 : headAt j.r j.h ⟨pt j z k,b⟩ = headAt j.r j.h ⟨pt j z k,date a i⟩ := by
        unfold headAt
        exact congrArg j.r.state (s _)
      have h1 : (headAt j.r j.h ⟨pt j z k,date a i⟩).kind = .member := c0.1
      have h2 : ((headAt j.r j.h ⟨pt j z k,date a i⟩).addr.val:ℤ) = k := c0.2
      unfold resident
      rw [h0]
      exact ⟨by rw [h1]; trivial,by rw [h1]; decide,by rw [h2]; rfl⟩
    obtain ⟨D,adj,my,link,no⟩ := j.cut_peer rs mem high' mid
      (W.guards (by omega) (by omega) ((date_le.mpr (Nat.zero_le _)).trans lb) (bn.trans (date_le.mpr nN))) (cohort_congr s w.cohort) held
    exact no (acc D adj my link))
  rcases top n (by omega) nN k k0 kQ with h|h
  · exact h
  · exfalso
    unfold lastWork at z0
    rw [ite_eq_left (by exact ⟨(whole.claims (H.row n (by omega) nN) k0 kQ).1,h⟩)] at z0
    have := (march_range (j.data (pt j z k) (date a n)).marchWait).1
    split_ifs at z0
    omega

/-- **The wave.** The pitches at a gap up to g from the centre have begun the new period (g+1)·136 upper dwells after the row was topped. -/
theorem Tallm.wave (H : Tallm j z a m₀ N M) (W : Window j z a N) (top : ∀ i, m₀ ≤ i → i ≤ N → topped j z a i) (g : ℕ) :
    ∀ k : ℤ, 0 ≤ k → k < j.s.Q → |k-center j.s| ≤ g → ∀ n, m₀+(g+1)*(136*highN j.s) ≤ n → n ≤ N → rowAge j z a k n ≤ j.s.Q := by
  have two := two_le j
  have ec : center j.s = ((j.s.Q/2:ℕ):ℤ) := by unfold center; omega
  induction g with
  | zero =>
    intro k k0 kQ kg n ln nN
    have := abs_cases (k-center j.s)
    refine H.crosses W top k0 kQ le_rfl (fun i _ _ => ⟨fun h => ?_,fun h => ?_⟩) (by omega) nN <;> omega
  | succ g ih =>
    intro k k0 kQ kg n ln nN
    have e : (g+1+1)*(136*highN j.s) = (g+1)*(136*highN j.s)+136*highN j.s := by ring
    have := abs_cases (k-center j.s)
    refine H.crosses W top k0 kQ (m := m₀+(g+1)*(136*highN j.s)) (by omega) (fun i mi iN => ⟨fun h => ?_,fun h => ?_⟩) (by omega) nN
    · have := abs_cases (k+1-center j.s)
      exact ih (k+1) (by omega) (by omega) (by omega) i mi iN
    · have := abs_cases (k-1-center j.s)
      exact ih (k-1) (by omega) (by omega) (by omega) i mi iN

/-- **A high row begins its new period.** -/
theorem Tallm.passes (H : Tallm j z a m₀ N M) (W : Window j z a N) (early : highN j.s ≤ m₀) (late : j.s.Q*(266*highN j.s) ≤ m₀) (mN : m₀ ≤ N)
    (sites : armSites j z a N) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (ln : m₀+passM j M ≤ n) (nN : n ≤ N) : rowAge j z a k n ≤ j.s.Q := by
  unfold passM at ln
  have H' : Tallm j z a (m₀+topM j M) N M := ⟨H.far,H.room,H.above,fun i h => H.row i (by omega),fun i h => H.cold i (by omega),fun i h => H.split i (by omega)⟩
  have two := two_le j
  have ec : center j.s = ((j.s.Q/2:ℕ):ℤ) := by unfold center; omega
  have := abs_cases (k-center j.s)
  exact H'.wave W (fun i mi iN k k0 kQ => H.top W early late mN sites k0 kQ mi iN) j.s.Q k k0 kQ (by omega) n (by omega) nN

/-- **From a high pitch on:** the row is young at some date, or it stays tall. -/
theorem tallm_or_young (Bm : M+11*j.s.Q < j.s.U) (W : Window j z a N) (early : highN j.s ≤ m₀) (row : ∀ i, m₀ ≤ i → i ≤ N → whole j z a i)
    (cold : ∀ i, m₀ ≤ i → i ≤ N → ∀ k : ℤ, 0 ≤ k → k < j.s.Q → (j.A.F (j.A.h (pt j z k) (date a i))).frozen.val = 0)
    (k0 : 0 ≤ k) (kQ : k < j.s.Q) (high : j.s.U ≤ rowAge j z a k m₀+M) (no : ∀ i, m₀ ≤ i → i ≤ N → ¬young j z a i) :
    ∀ i, m₀ ≤ i → i ≤ N → (∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z a k i ≤ j.s.Q ∨ j.s.U ≤ rowAge j z a k i+(M+j.s.Q)) ∧
      ∃ k : ℤ, 0 ≤ k ∧ k < j.s.Q ∧ j.s.U ≤ rowAge j z a k i+(M+j.s.Q) := by
  have two := two_le j
  have B := big_age W.fund
  have ec : center j.s = ((j.s.Q/2:ℕ):ℤ) := by unfold center; omega
  intro i mi
  induction i, mi using Nat.le_induction with
  | base =>
    intro mN
    refine ⟨fun k' k0' kQ' => ?_,k,k0,kQ,by omega⟩
    have := abs_cases (k'-k)
    have := profile (M := M) (row m₀ le_rfl mN) k0 kQ high j.s.Q k' k0' kQ' (by omega)
    omega
  | succ i mi ih =>
    intro iN
    obtain ⟨sp,k₁,k10,k1Q,hk⟩ := ih (by omega)
    have near : ∀ k' : ℤ, 0 ≤ k' → k' < j.s.Q → ∀ D : ℕ, |k'-k₁| ≤ D → rowAge j z a k' i ≤ D ∨ j.s.U ≤ rowAge j z a k' i+(M+j.s.Q) := by
      intro k' k0' kQ' D hD
      have := profile (M := M+j.s.Q) (row i mi (by omega)) k10 k1Q hk D k' k0' kQ' hD
      have h2 := abs_cases (k'-k₁)
      have p2 := profile (M := M+j.s.Q) (row i mi (by omega)) k10 k1Q hk (j.s.Q-1) k' k0' kQ' (by omega)
      have := sp k' k0' kQ'
      omega
    have st : ∀ k' : ℤ, 0 ≤ k' → k' < j.s.Q → rowAge j z a k' (i+1) = rowAge j z a k' i ∨ rowAge j z a k' (i+1) = rowAge j z a k' i+1 ∨
        (rowAge j z a k' (i+1) = 0 ∧ rowAge j z a k' i+1 = j.s.U) := fun k' k0' kQ' =>
      W.age_walk (by omega) iN k0' kQ' (whole.claims (row i mi (by omega)) k0' kQ') (whole.claims (row (i+1) (by omega) iN) k0' kQ')
        (cold i mi (by omega) k' k0' kQ')
    have new : ∀ k' : ℤ, 0 ≤ k' → k' < j.s.Q → rowAge j z a k' (i+1) ≤ j.s.Q ∨ j.s.U ≤ rowAge j z a k' (i+1)+(M+j.s.Q) := by
      intro k' k0' kQ'
      have h2 := abs_cases (k'-k₁)
      have := near k' k0' kQ' (j.s.Q-1) (by omega)
      have := st k' k0' kQ'
      omega
    refine ⟨new,?_⟩
    by_contra none
    push Not at none
    refine no (i+1) (by omega) iN ⟨fun k' k0' kQ' => (new k' k0' kQ').resolve_right (by have := none k' k0' kQ'; omega),?_⟩
    have c0 : 0 ≤ center j.s := by omega
    have cQ : center j.s < j.s.Q := by omega
    have h2 := abs_cases (center j.s-k₁)
    have a1 := near (center j.s) c0 cQ (j.s.Q/2) (by omega)
    have a2 := st (center j.s) c0 cQ
    have a3 := none (center j.s) c0 cQ
    omega

/-- **A row with a high pitch rolls over.** -/
theorem rolls_high_far (Bf : 14000000000*j.s.Q ≤ M) (Bm : M+11*j.s.Q < j.s.U)
    (Bg : j.s.compute+M+272*j.s.Q < j.s.U) (W : Window j z a N) (early : highN j.s ≤ m₀) (late : j.s.Q*(266*highN j.s) ≤ m₀) (row : ∀ i, m₀ ≤ i → i ≤ N → whole j z a i)
    (cold : ∀ i, m₀ ≤ i → i ≤ N → ∀ k : ℤ, 0 ≤ k → k < j.s.Q → (j.A.F (j.A.h (pt j z k) (date a i))).frozen.val = 0)
    (sites : armSites j z a N) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (high : j.s.U ≤ rowAge j z a k m₀+M) (long : m₀+passM j (M+j.s.Q) ≤ N) :
    ∃ i, m₀ ≤ i ∧ i ≤ N ∧ young j z a i := by
  by_contra no
  push Not at no
  have key := tallm_or_young Bm W early row cold k0 kQ high no
  have H : Tallm j z a m₀ N (M+j.s.Q) := ⟨by omega,by omega,by omega,row,cold,fun i x y => (key i x y).1⟩
  obtain ⟨k,k0,kQ,h⟩ := (key N (by omega) le_rfl).2
  have := H.passes W early late (by omega) sites k0 kQ long le_rfl
  have := big_age W.fund
  have := two_le j
  omega

end
end Gacs.Paper.SteadyBirth
