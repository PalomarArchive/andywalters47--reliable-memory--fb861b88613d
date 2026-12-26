module

public import Cont.Highrow
public import Cont.Tallarm
public import Cont.Ripens

/-! **The high part of a whole row climbs to the last age**, with its own arms, whatever its retire bits are. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m m₀ T : ℕ}

/-- **Nothing holds a member of the row** whose neighbour toward the centre is one age ahead and whose neighbour away
from the centre is level. An end needs also its outer side to be loose. -/
theorem row_free_high {k i : ℕ} (c0 : claim j z k (date a i)) (pos : rowAge j z a k i ≠ 0) (kQ : k < j.s.Q)
    (low : rowAge j z a k i+1 < j.s.U)
    (right : k+1 < j.s.Q → if k < j.s.Q/2 then rowAge j z a k i+1 ≤ rowAge j z a ((k+1:ℕ):ℤ) i
      else rowAge j z a k i ≤ rowAge j z a ((k+1:ℕ):ℤ) i)
    (left : 1 ≤ k → if j.s.Q/2 < k then rowAge j z a k i+1 ≤ rowAge j z a ((k-1:ℕ):ℤ) i
      else rowAge j z a k i ≤ rowAge j z a ((k-1:ℕ):ℤ) i)
    (e0 : k = 0 → Ext.looseAt j (pt j z k) (date a i) false) (e1 : k+1 = j.s.Q → Ext.looseAt j (pt j z k) (date a i) true)
    (dir : Bool) :
    Ext.looseAt j (pt j z k) (date a i) dir := by
  have mid : center j.s = ((j.s.Q/2:ℕ):ℤ) := by unfold center; omega
  have ck : ((j.A.F (j.A.h (pt j z k) (date a i))).addr.val:ℤ) = k := c0.2
  have ng : (j.data (pt j z k) (date a i)).repair.toCell.kind ≠ .germ := by
    rw [show (j.data (pt j z k) (date a i)).repair.toCell.kind = .member from c0.1]
    exact fun h => Kind.noConfusion h
  cases dir
  · by_cases k1 : 1 ≤ k
    · have nb : Gap15.near j.A (pt j z k) false = pt j z ((k-1:ℕ):ℤ) := by
        rw [near_left]; congr 1; omega
      unfold Ext.looseAt
      rw [nb]
      intro sib
      have lf := left k1
      refine member_loose sib ng (fun h => pos h.1) low (fun ad far => ?_) (fun ad far => ?_)
      · have ad' : ((j.A.F (j.A.h (pt j z ((k-1:ℕ):ℤ)) (date a i))).addr.val:ℤ) = (k:ℤ)+sign false :=
          ad.trans (congrArg (fun q : ℤ => q+sign false) ck)
        have far' : |((j.A.F (j.A.h (pt j z ((k-1:ℕ):ℤ)) (date a i))).addr.val:ℤ)-center j.s| <
          |((j.A.F (j.A.h (pt j z k) (date a i))).addr.val:ℤ)-center j.s| := far
        rw [ad',ck,mid] at far'
        have s0 : sign false = -1 := rfl
        rw [s0] at far'
        have := abs_cases ((k:ℤ)+-1-((j.s.Q/2:ℕ):ℤ))
        have := abs_cases ((k:ℤ)-((j.s.Q/2:ℕ):ℤ))
        rw [ite_eq_left (by omega)] at lf
        exact lf
      · have ad' : ((j.A.F (j.A.h (pt j z ((k-1:ℕ):ℤ)) (date a i))).addr.val:ℤ) = (k:ℤ)+sign false :=
          ad.trans (congrArg (fun q : ℤ => q+sign false) ck)
        have far' : |((j.A.F (j.A.h (pt j z k) (date a i))).addr.val:ℤ)-center j.s| <
          |((j.A.F (j.A.h (pt j z ((k-1:ℕ):ℤ)) (date a i))).addr.val:ℤ)-center j.s| := far
        rw [ad',ck,mid] at far'
        have s0 : sign false = -1 := rfl
        rw [s0] at far'
        have := abs_cases ((k:ℤ)+-1-((j.s.Q/2:ℕ):ℤ))
        have := abs_cases ((k:ℤ)-((j.s.Q/2:ℕ):ℤ))
        rw [ite_eq_right (by omega)] at lf
        exact lf
    · exact e0 (by omega)
  · by_cases k1 : k+1 < j.s.Q
    · have nb : Gap15.near j.A (pt j z k) true = pt j z ((k+1:ℕ):ℤ) := by
        rw [near_right]; congr 1
      unfold Ext.looseAt
      rw [nb]
      intro sib
      have rt := right k1
      refine member_loose sib ng (fun h => pos h.1) low (fun ad far => ?_) (fun ad far => ?_)
      · have ad' : ((j.A.F (j.A.h (pt j z ((k+1:ℕ):ℤ)) (date a i))).addr.val:ℤ) = (k:ℤ)+sign true :=
          ad.trans (congrArg (fun q : ℤ => q+sign true) ck)
        have far' : |((j.A.F (j.A.h (pt j z ((k+1:ℕ):ℤ)) (date a i))).addr.val:ℤ)-center j.s| <
          |((j.A.F (j.A.h (pt j z k) (date a i))).addr.val:ℤ)-center j.s| := far
        rw [ad',ck,mid] at far'
        have s1 : sign true = 1 := rfl
        rw [s1] at far'
        have := abs_cases ((k:ℤ)+1-((j.s.Q/2:ℕ):ℤ))
        have := abs_cases ((k:ℤ)-((j.s.Q/2:ℕ):ℤ))
        rw [ite_eq_left (by omega)] at rt
        exact rt
      · have ad' : ((j.A.F (j.A.h (pt j z ((k+1:ℕ):ℤ)) (date a i))).addr.val:ℤ) = (k:ℤ)+sign true :=
          ad.trans (congrArg (fun q : ℤ => q+sign true) ck)
        have far' : |((j.A.F (j.A.h (pt j z k) (date a i))).addr.val:ℤ)-center j.s| <
          |((j.A.F (j.A.h (pt j z ((k+1:ℕ):ℤ)) (date a i))).addr.val:ℤ)-center j.s| := far
        rw [ad',ck,mid] at far'
        have s1 : sign true = 1 := rfl
        rw [s1] at far'
        have := abs_cases ((k:ℤ)+1-((j.s.Q/2:ℕ):ℤ))
        have := abs_cases ((k:ℤ)-((j.s.Q/2:ℕ):ℤ))
        rw [ite_eq_right (by omega)] at rt
        exact rt
    · exact e1 (by omega)

/-- **An end is loose** when its first arm cell is level with it. A cut link does not cross the end of a colony. -/
theorem end_loose_high {b : Bool} {k : ℤ} (c0 : claim j z k (date a n)) (e : k = if b then (j.s.Q:ℤ)-1 else 0)
    (low : ageOf j (pt j z k) (date a n)+1 < j.s.U)
    (pos : 0 < ageOf j (pt j z k) (date a n))
    (arm : Ext.onAt j (pt j z k) b a 1 n → ageOf j (pt j z k) (date a n) ≤ Ext.ageAt j (pt j z k) b a 1 n+1 → ageOf j (pt j z k) (date a n) ≤ Ext.ageAt j (pt j z k) b a 1 n) :
    Ext.looseAt j (pt j z k) (date a n) b := by
  have two := two_le j
  have big := (stages j.s).2.2.2.2.2
  have ck : ((j.data (pt j z k) (date a n)).repair.toCell.addr.val:ℤ) = k := c0.2
  have mk : (j.data (pt j z k) (date a n)).repair.toCell.kind = .member := c0.1
  have out : Gap15.near j.A (pt j z k) b = Ext.spot j (pt j z k) b ((1:ℕ):ℤ) := by
    have h := Ext.spot_out (j := j) (o := pt j z k) (D := b) 0
    rw [show Ext.spot j (pt j z k) b ((0:ℕ):ℤ) = pt j z k by unfold Ext.spot pt; push_cast; ring] at h
    exact h
  unfold Ext.looseAt
  rw [out]
  intro sib
  have sib' := sib
  obtain ⟨_,ly,w,_,_⟩ := sib'
  rcases w with ⟨cm,ad,gm,_⟩|⟨ix,_⟩
  · have ng : (j.data (Ext.spot j (pt j z k) b ((1:ℕ):ℤ)) (date a n)).kind ≠ .germ := fun h => by
      have := gm.mpr h
      rw [mk] at this
      exact Kind.noConfusion this
    have ad' : ((j.data (Ext.spot j (pt j z k) b ((1:ℕ):ℤ)) (date a n)).repair.addr.val:ℤ) = k+sign b :=
      ad.trans (congrArg (fun q : ℤ => q+sign b) ck)
    have aw : away j.s b (j.data (Ext.spot j (pt j z k) b ((1:ℕ):ℤ)) (date a n)).repair.addr.val = 1 := by
      rw [ad',e]
      cases b <;> simp [away,sign]
    have on : Ext.onAt j (pt j z k) b a 1 n := ⟨(Ext.kin_at (D := b) ly ng (by omega)).1 (by omega),by rw [aw]; rfl⟩
    have le := arm on (Ext.layer_of sib pos low).1
    refine member_loose sib (by rw [mk]; exact fun h => Kind.noConfusion h) (fun h => ?_) low (fun _ far => ?_) (fun _ _ => le)
    · have U3 : 3 ≤ (p.lev j.n).U := by
        have : 4*j.s.Q ≤ j.s.U := le_add_self
        change 3 ≤ j.s.U
        omega
      rcases cm with ⟨_,l⟩|⟨_,l⟩ <;> unfold Thirteen.layer at l <;> omega
    · exfalso
      unfold centerDist center at far
      rw [ad,ck,e] at far
      change |_-(j.s.Q:ℤ)/2| < |_-(j.s.Q:ℤ)/2| at far
      have := abs_cases ((if b then (j.s.Q:ℤ)-1 else 0)+sign b-(j.s.Q:ℤ)/2)
      have := abs_cases ((if b then (j.s.Q:ℤ)-1 else 0)-(j.s.Q:ℤ)/2)
      cases b <;> simp only [sign,ite_true,ite_false,Bool.false_eq_true] at * <;> omega
  · exfalso
    unfold index at ix
    have qp : (0:ℤ) < j.s.Q := by omega
    have r0 := Int.emod_nonneg ((j.data (Ext.spot j (pt j z k) b ((1:ℕ):ℤ)) (date a n)).repair.toCell.addr.val:ℤ) qp.ne'
    have r1 := Int.emod_lt_of_pos ((j.data (Ext.spot j (pt j z k) b ((1:ℕ):ℤ)) (date a n)).repair.toCell.addr.val:ℤ) qp
    change (_ % _ : ℤ) = ((j.data (pt j z k) (date a n)).repair.toCell.addr.val:ℤ) % (j.s.Q:ℤ)+sign b at ix
    have kr := claim_range c0
    rw [ck,Int.emod_eq_of_lt kr.1 kr.2] at ix
    change 0 ≤ _ % (j.s.Q:ℤ) at r0
    change _ % (j.s.Q:ℤ) < (j.s.Q:ℤ) at r1
    rw [ix] at r0 r1
    cases b
    · simp only [sign,ite_false,Bool.false_eq_true] at e r0; omega
    · simp only [sign,ite_true] at e r1; omega

/-- The age of a pitch, where a pitch which has begun a new period counts as one at the last age. -/
def virt (j : Stage p d) (z : ℤ) (a : ℕ) (k : ℤ) (n : ℕ) : ℕ := if rowAge j z a k n ≤ j.s.Q then j.s.U-1 else rowAge j z a k n

/-- A whole row, not frozen, whose pitches are low (age ≤ Q) or high (the last 1403·Q ages). -/
structure Tall (j : Stage p d) (z : ℤ) (a m₀ N : ℕ) : Prop where
  row : ∀ i, m₀ ≤ i → i ≤ N → whole j z a i
  cold : ∀ i, m₀ ≤ i → i ≤ N → ∀ k : ℤ, 0 ≤ k → k < j.s.Q → (j.A.F (j.A.h (pt j z k) (date a i))).frozen.val = 0
  split : ∀ i, m₀ ≤ i → i ≤ N → ∀ k : ℤ, 0 ≤ k → k < j.s.Q → rowAge j z a k i ≤ j.s.Q ∨ j.s.U ≤ rowAge j z a k i+1403*j.s.Q

theorem big_age (F : funded j.s) : 13000000000*j.s.Q ≤ j.s.U ∧ growAt j.s+1500*j.s.Q < j.s.U ∧ 200*j.s.Q < growAt j.s-j.s.Q := by
  have r := Ext.room F
  have f := F.fit
  have e1 : expandAges = 3000000000 := rfl
  have e2 : shrinkAges = 10200000000 := rfl
  rw [e1,e2] at f
  have := (stages j.s).1
  omega

theorem Tall.step (T : Tall j z a m₀ N) (W : Window j z a N) (early : highN j.s ≤ m₀) {i : ℕ} (mi : m₀ ≤ i) (iN : i+1 ≤ N)
    (k0 : 0 ≤ k) (kQ : k < j.s.Q) :
    (rowAge j z a k i ≤ j.s.Q → rowAge j z a k (i+1) ≤ j.s.Q) ∧ virt j z a k i ≤ virt j z a k (i+1) := by
  have B := big_age W.fund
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

theorem Tall.mono (T : Tall j z a m₀ N) (W : Window j z a N) (early : highN j.s ≤ m₀) {i i' : ℕ} (mi : m₀ ≤ i) (ii : i ≤ i')
    (iN : i' ≤ N) (k0 : 0 ≤ k) (kQ : k < j.s.Q) : virt j z a k i ≤ virt j z a k i' := by
  induction i', ii using Nat.le_induction with
  | base => exact le_rfl
  | succ n ii ih => exact (ih (by omega)).trans (T.step W early (by omega) iN k0 kQ).2

/-- A shorter window. -/
theorem Window.trunc (W : Window j z a N) {N' : ℕ} (le : N' ≤ N) : Window j z a N' where
  fund := W.fund
  warm := W.warm
  tests := fun k k0 kQ v lo hi => W.tests k k0 kQ v lo (hi.trans (date_le.mpr le))
  graft := fun k k0 kQ u w lo hi => W.graft k k0 kQ u w lo (hi.trans (date_le.mpr le))
  pure := fun k dir t lo hi => W.pure k dir t lo (hi.trans (date_le.mpr le))

/-- A high pitch below the last age has only high neighbours. -/
theorem Tall.beside (T : Tall j z a m₀ N) (F : funded j.s) {i : ℕ} (mi : m₀ ≤ i) (iN : i ≤ N) (k0 : 0 ≤ k) (kQ : k+1 < j.s.Q) :
    (j.s.Q < rowAge j z a k i → rowAge j z a k i+1 < j.s.U → j.s.Q < rowAge j z a (k+1) i) ∧
      (j.s.Q < rowAge j z a (k+1) i → rowAge j z a (k+1) i+1 < j.s.U → j.s.Q < rowAge j z a k i) := by
  have B := big_age F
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

theorem virt_high {n : ℕ} (h : j.s.Q < rowAge j z a k n) : virt j z a k n = rowAge j z a k n := ite_eq_right (by omega)

/-- From one upper dwell after the start on, a pitch of a high row below the last age has at most 132 calls left. -/
theorem Tall.fresh (T : Tall j z a m₀ N) (W : Window j z a N) (early : highN j.s ≤ m₀) {k i : ℕ} (kQ : k < j.s.Q)
    (mi : m₀+highN j.s ≤ i) (iN : i ≤ N) (low : virt j z a (k:ℤ) i+1 < j.s.U) : rowLeft j z a (k:ℤ) i ≤ 132 := by
  refine W.counter_fresh (by omega) (by omega) (by omega) iN fun i' x y => ?_
  have m := T.mono W early (i := i') (i' := i) (k := (k:ℤ)) (by omega) y iN (by omega) (by omega)
  have r : rowAge j z a (k:ℤ) i' < j.s.U-1 := by
    unfold virt at m low
    split_ifs at m low <;> omega
  exact ⟨whole.claims (T.row i' (by omega) (by omega)) (by omega) (by omega),T.cold i' (by omega) (by omega) k (by omega) (by omega),.inr r⟩

/-- **The joint clock of a high row and its arms.** -/
theorem Tall.clocked (T : Tall j z a m₀ N) (W : Window j z a N) (early : highN j.s ≤ m₀) (late : j.s.Q*(266*highN j.s) ≤ m₀) (mN : m₀ ≤ N)
    (fresh : ∀ k : ℕ, k < j.s.Q → ∀ i, m₀ ≤ i → i ≤ N → virt j z a (k:ℤ) i+1 < j.s.U → rowLeft j z a (k:ℤ) i ≤ 132)
    (sites : armSites j z a N) :
    Kept132 (highN j.s) j.s.Q (j.s.Q/2) j.s.U (N-m₀) (fun k n => virt j z a (k:ℤ) (m₀+n))
      (fun k n => ∀ dir, Ext.looseAt j (pt j z (k:ℤ)) (date a (m₀+n)) dir)
      (fun b m n => Ext.aboveAt j (endOf j z b) b (growAt j.s-j.s.Q) a m (m₀+n))
      (fun b m n => if m = 0 then virt j z a ((if b then j.s.Q-1 else 0 : ℕ):ℤ) (m₀+n) else Ext.ageAt j (endOf j z b) b a m (m₀+n))
      (fun _ _ => False) := by
  have two := two_le j
  have B := big_age W.fund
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
        have := a0 k0 ⟨on,by omega⟩
        rw [hi.2,ite_eq_right one_ne_zero] at this
        exact this
      exact key
    · refine end_loose_high (b := true) c0 (by simp only [ite_true]; omega) low' (by change 0 < rowAge j z a (k:ℤ) (m₀+i); omega) ?_
      have e : pt j z (k:ℤ) = endOf j z true := by unfold endOf; simp only [ite_true]; congr 1; omega
      have key : Ext.onAt j (pt j z (k:ℤ)) true a 1 (m₀+i) → rowAge j z a (k:ℤ) (m₀+i) ≤ Ext.ageAt j (pt j z (k:ℤ)) true a 1 (m₀+i)+1 →
          rowAge j z a (k:ℤ) (m₀+i) ≤ Ext.ageAt j (pt j z (k:ℤ)) true a 1 (m₀+i) := fun on le => by
        rw [e] at on le ⊢
        have := a1 k1 ⟨on,by omega⟩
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

/-- The dates in which a high row comes to the last age. -/
def topN (j : Stage p d) : ℕ := (132*(j.s.U-2-(growAt j.s-j.s.Q))+737*j.s.Q+2)*highN j.s

/-- **Every pitch of a high row comes to the last age, or has crossed it.** -/
theorem Tall.top (T : Tall j z a m₀ N) (W : Window j z a N) (early : highN j.s ≤ m₀) (late : j.s.Q*(266*highN j.s) ≤ m₀) (mN : m₀ ≤ N)
    (sites : armSites j z a N) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (ln : m₀+topN j ≤ n) (nN : n ≤ N) :
    rowAge j z a k n ≤ j.s.Q ∨ rowAge j z a k n+1 = j.s.U := by
  have B := big_age W.fund
  have two := two_le j
  have H1 : highN j.s ≤ j.s.Q*highN j.s := Nat.le_mul_of_pos_left _ (by omega)
  have _ := mN
  have eT : topN j = (132*(j.s.U-2-(growAt j.s-j.s.Q))+736*j.s.Q+2)*highN j.s+j.s.Q*highN j.s := by unfold topN; ring
  have T' : Tall j z a (m₀+highN j.s) N := ⟨fun i h => T.row i (by omega),fun i h => T.cold i (by omega),fun i h => T.split i (by omega)⟩
  have R := T'.clocked W (by omega) (by omega) (by omega) (fun k kQ i x y lo => T.fresh W early kQ x y lo) sites
  obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le k0
  have virt_base : ∀ (k : ℕ) n, k < j.s.Q → n ≤ N-(m₀+highN j.s) → growAt j.s-j.s.Q+1 ≤ virt j z a (k:ℤ) (m₀+highN j.s+n) := fun k n kQ nN => by
    have := T.split (m₀+highN j.s+n) (by omega) (by omega) k (by omega) (by omega)
    unfold virt
    split_ifs <;> omega
  have key := R.climbs (B0 := growAt j.s-j.s.Q+1) (by omega) (by omega) virt_base (fun b m n nN on => by
    by_cases m0 : m = 0
    · rw [ite_eq_left m0]; exact virt_base _ n (by cases b <;> simp only [ite_true,ite_false,Bool.false_eq_true] <;> omega) nN
    · rw [ite_eq_right m0]; exact on.2) (j.s.U-2-(growAt j.s-j.s.Q)) (by omega) k (by omega) (n-(m₀+highN j.s)) (by
      have : (132*(j.s.U-2-(growAt j.s-j.s.Q))+66*gap (j.s.Q/2) k+Kept132.slack j.s.Q (j.s.U-2-(growAt j.s-j.s.Q)))*highN j.s ≤
          (132*(j.s.U-2-(growAt j.s-j.s.Q))+736*j.s.Q+2)*highN j.s :=
        Nat.mul_le_mul_right _ (by
          have g1 : gap (j.s.Q/2) k ≤ j.s.Q := by unfold gap; omega
          have g2 := min_le_right (j.s.U-2-(growAt j.s-j.s.Q)-1) j.s.Q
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
