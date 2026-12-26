module

public import Cont.Tallm
public import Cont.Lagout

/-! **The clock of a high row whose arms may be detached.** Above the age `stopAt` an arm needs no root. An arm which has lost the contact and is
more than one age behind the end member does not hold it. So only the arms which have (or regain) the contact count. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m : ℕ} {m₀ T M : ℕ}

/-- No arm at all. -/
theorem Climb.none {H Q U N : ℕ} {on : ℕ → ℕ → Prop} {age : ℕ → ℕ → ℕ} (no : ∀ m n, ¬on m n) :
    Climb H Q U N on age (fun _ _ => 1) (fun _ => False) (fun _ _ => False) (fun _ _ => True) := by
  have dead {m b c : ℕ} (bc : b ≤ c) (al : ∀ i, b ≤ i → i ≤ c → on m i) : False := no m b (al b le_rfl bc)
  exact ⟨no 0,no (Q+1),fun _ _ _ bc _ al => (dead bc al).elim,fun _ _ _ _ _ _ h => (no _ _ h).elim,fun _ _ _ _ h => (no _ _ h).elim,
    fun _ _ _ bc _ al _ => (dead bc al).elim,
    fun _ b c _ _ al _ _ => ⟨fun i x y => (dead (by omega) al).elim,fun i x y => (dead (by omega) al).elim⟩,
    fun _ b c _ bc _ al _ _ => (dead bc al).elim,fun _ _ => le_rfl,fun _ _ _ _ _ h => (no _ _ h).elim,fun _ _ _ h => h.elim,
    fun _ b c bc _ al => (dead (by omega) al).elim,fun _ _ h => (no _ _ h).elim,fun _ _ _ _ h => (no _ _ h).elim,
    ⟨fun _ _ => True,fun _ _ _ _ _ _ h => (no _ _ h).elim,fun _ b _ _ _ _ _ _ al => (no _ _ (al b le_rfl (by omega)).1.1).elim⟩⟩

/-- **The joint clock of a high row and of the arms which count.** -/
theorem Tallm.clocked_by (act : Bool → Prop) (T : Tallm j z a m₀ N M) (W : Window j z a N) (early : highN j.s ≤ m₀) (late : j.s.Q*(266*highN j.s) ≤ m₀) (mN : m₀ ≤ N)
    (fresh : ∀ k : ℕ, k < j.s.Q → ∀ i, m₀ ≤ i → i ≤ N → virt j z a (k:ℤ) i+1 < j.s.U → rowLeft j z a (k:ℤ) i ≤ 132)
    (sites : armSites j z a N)
    (idle : ∀ b, ¬act b → ∀ i, m₀ ≤ i → i ≤ N → j.s.Q < rowAge j z a ((if b then j.s.Q-1 else 0 : ℕ):ℤ) i → Ext.onAt j (endOf j z b) b a 1 i →
      rowAge j z a ((if b then j.s.Q-1 else 0 : ℕ):ℤ) i ≤ Ext.ageAt j (endOf j z b) b a 1 i+1 →
        rowAge j z a ((if b then j.s.Q-1 else 0 : ℕ):ℤ) i ≤ Ext.ageAt j (endOf j z b) b a 1 i) :
    Kept132 (highN j.s) j.s.Q (j.s.Q/2) j.s.U (N-m₀) (fun k n => virt j z a (k:ℤ) (m₀+n))
      (fun k n => ∀ dir, Ext.looseAt j (pt j z (k:ℤ)) (date a (m₀+n)) dir)
      (fun b m n => act b ∧ Ext.aboveAt j (endOf j z b) b (growAt j.s-j.s.Q) a m (m₀+n))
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
        by_cases ab : act false
        swap
        · have := idle false ab (m₀+i) (by omega) (by omega) (by simpa [k0] using hi.1) on (by simpa [k0] using le)
          simpa [k0] using this
        have := a0 k0 ⟨ab,on,arm_past (sites false) (by omega) (by omega) on (by omega)⟩
        rw [hi.2,ite_eq_right one_ne_zero] at this
        exact this
      exact key
    · refine end_loose_high (b := true) c0 (by simp only [ite_true]; omega) low' (by change 0 < rowAge j z a (k:ℤ) (m₀+i); omega) ?_
      have e : pt j z (k:ℤ) = endOf j z true := by unfold endOf; simp only [ite_true]; congr 1; omega
      have key : Ext.onAt j (pt j z (k:ℤ)) true a 1 (m₀+i) → rowAge j z a (k:ℤ) (m₀+i) ≤ Ext.ageAt j (pt j z (k:ℤ)) true a 1 (m₀+i)+1 →
          rowAge j z a (k:ℤ) (m₀+i) ≤ Ext.ageAt j (pt j z (k:ℤ)) true a 1 (m₀+i) := fun on le => by
        rw [e] at on le ⊢
        have ek : k = j.s.Q-1 := by omega
        by_cases ab : act true
        swap
        · have := idle true ab (m₀+i) (by omega) (by omega) (by simpa [← ek] using hi.1) on (by simpa [← ek] using le)
          simpa [← ek] using this
        have := a1 k1 ⟨ab,on,arm_past (sites true) (by omega) (by omega) on (by omega)⟩
        rw [hi.2,ite_eq_right one_ne_zero] at this
        exact this
      exact key
  · by_cases ab : act b
    swap
    · exact ⟨_,_,_,_,Climb.none (by simp [ab])⟩
    simp only [ab,true_and]
    have C := Ext.strip_high (D := b) (o := endOf j z b) (a := a+(m₀+S)) (N := N-(m₀+S)) (g := growAt j.s-j.s.Q) (by omega)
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

/-- **Every pitch of a high row comes to the last age, or has crossed it**, counted from the ages which the row and the arms really have. -/
theorem Tallm.top_by (act : Bool → Prop) (T : Tallm j z a m₀ N M) (W : Window j z a N) (early : highN j.s ≤ m₀) (late : j.s.Q*(266*highN j.s) ≤ m₀)
    (sites : armSites j z a N)
    (idle : ∀ b, ¬act b → ∀ i, m₀ ≤ i → i ≤ N → j.s.Q < rowAge j z a ((if b then j.s.Q-1 else 0 : ℕ):ℤ) i → Ext.onAt j (endOf j z b) b a 1 i →
      rowAge j z a ((if b then j.s.Q-1 else 0 : ℕ):ℤ) i ≤ Ext.ageAt j (endOf j z b) b a 1 i+1 →
        rowAge j z a ((if b then j.s.Q-1 else 0 : ℕ):ℤ) i ≤ Ext.ageAt j (endOf j z b) b a 1 i)
    {c : ℕ} (c1 : 1 ≤ c) (cM : c ≤ M) (row : ∀ k : ℕ, k < j.s.Q → j.s.U ≤ virt j z a (k:ℤ) m₀+c)
    (arms : ∀ b, act b → ∀ m n, m₀ ≤ n → n ≤ N → Ext.aboveAt j (endOf j z b) b (growAt j.s-j.s.Q) a m n →
      j.s.U ≤ Ext.ageAt j (endOf j z b) b a m n+c)
    (k0 : 0 ≤ k) (kQ : k < j.s.Q) (ln : m₀+topM j c ≤ n) (nN : n ≤ N) :
    rowAge j z a k n ≤ j.s.Q ∨ rowAge j z a k n+1 = j.s.U := by
  have B := big_age W.fund
  have Bm := T.room
  have Bf := T.far
  have two := two_le j
  have H1 : highN j.s ≤ j.s.Q*highN j.s := Nat.le_mul_of_pos_left _ (by omega)
  have eT : topM j c = (132*c+736*j.s.Q+2)*highN j.s+j.s.Q*highN j.s := by unfold topM; ring
  have T' : Tallm j z a (m₀+highN j.s) N M := ⟨T.far,T.room,T.above,fun i h => T.row i (by omega),fun i h => T.cold i (by omega),fun i h => T.split i (by omega)⟩
  have R := T'.clocked_by act W (by omega) (by omega) (by omega) (fun k kQ i x y lo => T.fresh W early kQ x y lo) sites
    (fun b ab i x y => idle b ab i (by omega) y)
  obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le k0
  have virt_base : ∀ (k : ℕ) n, k < j.s.Q → n ≤ N-(m₀+highN j.s) → j.s.U-c ≤ virt j z a (k:ℤ) (m₀+highN j.s+n) := fun k n kQ nN => by
    have h1 := row k kQ
    have h2 := T.mono W early (i := m₀) (i' := m₀+highN j.s+n) (k := (k:ℤ)) le_rfl (by omega) (by omega) (by omega) (by omega)
    omega
  have key := R.climbs (B0 := j.s.U-c) (by omega) (by omega) virt_base (fun b m n nN on => by
    by_cases m0 : m = 0
    · rw [ite_eq_left m0]; exact virt_base _ n (by cases b <;> simp only [ite_true,ite_false,Bool.false_eq_true] <;> omega) nN
    · rw [ite_eq_right m0]; have := arms b on.1 m _ (by omega) (by omega) on.2; omega) (c-1) (by omega) k (by omega) (n-(m₀+highN j.s)) (by
      have : (132*(c-1)+66*gap (j.s.Q/2) k+Kept132.slack j.s.Q (c-1))*highN j.s ≤
          (132*c+736*j.s.Q+2)*highN j.s :=
        Nat.mul_le_mul_right _ (by
          have g1 : gap (j.s.Q/2) k ≤ j.s.Q := by unfold gap; omega
          have g2 := min_le_right (c-1-1) j.s.Q
          unfold Kept132.slack
          omega)
      omega) (by omega)
  rw [show m₀+highN j.s+(n-(m₀+highN j.s)) = n by omega] at key
  have t : rowAge j z a (k:ℤ) n < j.s.U := (j.A.F (j.A.h (pt j z k) (date a n))).age.isLt
  unfold virt at key
  split_ifs at key with q
  · exact .inl q
  · right; omega

end
end Gacs.Paper.SteadyBirth
