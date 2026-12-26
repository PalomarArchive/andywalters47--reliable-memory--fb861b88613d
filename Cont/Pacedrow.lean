module

public import Cont.RowclockC
public import Cont.Retired
public import Cont.Paced
public import Cont.Extinct

/-! **The clock of a row of members with its own arms**, on real cells. No condition on the ends of the row (`EndsLoose` is gone). -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m m₀ T : ℕ}

/-- **Nothing holds a member of the row** whose neighbour toward the centre is one age ahead and whose neighbour away
from the centre is level. An end needs also its outer side to be loose. -/
theorem row_free' (L : Lined j z a m₀ N) {k i : ℕ} (kQ : k < j.s.Q) (mi : m₀ ≤ i)
    (iN : i ≤ N) (low : rowAge j z a k i+1 < j.s.U)
    (right : k+1 < j.s.Q → if k < j.s.Q/2 then rowAge j z a k i+1 ≤ rowAge j z a ((k+1:ℕ):ℤ) i
      else rowAge j z a k i ≤ rowAge j z a ((k+1:ℕ):ℤ) i)
    (left : 1 ≤ k → if j.s.Q/2 < k then rowAge j z a k i+1 ≤ rowAge j z a ((k-1:ℕ):ℤ) i
      else rowAge j z a k i ≤ rowAge j z a ((k-1:ℕ):ℤ) i)
    (e0 : k = 0 → Ext.looseAt j (pt j z k) (date a i) false) (e1 : k+1 = j.s.Q → Ext.looseAt j (pt j z k) (date a i) true)
    (dir : Bool) :
    Ext.looseAt j (pt j z k) (date a i) dir := by
  obtain ⟨c0,_,_⟩ := L.row i mi iN k (by omega) (by omega)
  have nc (k' : ℤ) (h0 : 0 ≤ k') (hQ : k' < j.s.Q) : ¬(rowAge j z a k i = 0 ∧ rowAge j z a k' i = j.s.U-1) := by
    rcases L.cut i mi iN with h|h
    · have := h k (by omega) (by omega); omega
    · have := h k' h0 hQ; omega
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
      refine member_loose sib ng (nc ((k-1:ℕ):ℤ) (by omega) (by omega)) low (fun ad far => ?_) (fun ad far => ?_)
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
      refine member_loose sib ng (nc ((k+1:ℕ):ℤ) (by omega) (by omega)) low (fun ad far => ?_) (fun ad far => ?_)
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
theorem end_loose {b : Bool} {k : ℤ} (c0 : claim j z k (date a n)) (e : k = if b then (j.s.Q:ℤ)-1 else 0)
    (low : ageOf j (pt j z k) (date a n)+1 < j.s.U)
    (arm : Ext.onAt j (pt j z k) b a 1 n → ageOf j (pt j z k) (date a n) ≤ Ext.ageAt j (pt j z k) b a 1 n) :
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
    have le := arm on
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

/-- The end of the row on side b. -/
def endOf (j : Stage p d) (z : ℤ) (b : Bool) : ℤ := pt j z (if b then (j.s.Q:ℤ)-1 else 0)

/-- **A row of members with its arms is a clock record.** -/
theorem Window.clocked (W : Window j z a N) (L : Lined j z a m₀ N) (early : highN j.s ≤ m₀) (mN : m₀ ≤ N)
    (fresh : ∀ k : ℕ, k < j.s.Q → ∀ i, m₀ ≤ i → i ≤ N → rowLeft j z a (k:ℤ) i ≤ 132)
    (sites : ∀ b, ∀ k : ℕ, k ≤ j.s.Q+1 → Ext.Site j (Ext.spot j (endOf j z b) b (k:ℤ)) a N) :
    Kept132 (highN j.s) j.s.Q (j.s.Q/2) j.s.U (N-m₀) (fun k n => rowAge j z a (k:ℤ) (m₀+n))
      (fun k n => ∀ dir, Ext.looseAt j (pt j z (k:ℤ)) (date a (m₀+n)) dir)
      (fun b m n => Ext.onAt j (endOf j z b) b a m (m₀+n)) (fun b m n => Ext.ageAt j (endOf j z b) b a m (m₀+n))
      (fun _ _ => False) := by
  have two := two_le j
  refine ⟨fun k b c kQ bc cN => ?_,fun k b c kQ bc cN same low => ?_,fun k i kQ iN low right left a0 a1 _ _ dir => ?_,
    fun _ _ _ h => h.elim,fun b S SN => ?_,fun b n nN => ?_⟩
  · exact W.row_mono L early (by omega) (by omega) (by omega) (by omega) (by omega)
  · obtain ⟨i,il,_,ic,dir,nl⟩ := W.row_stall L early (k := (k:ℤ)) (m := m₀+b) (n := m₀+c) (by omega) (by omega)
      (by omega) (by omega) (by omega) same low (fresh k kQ _ (by omega) (by omega))
    exact ⟨i-m₀,by omega,by omega,fun h => nl (by have := h dir; rwa [Nat.add_sub_cancel' (by omega)] at this)⟩
  · have c0 := (L.row (m₀+i) (by omega) (by omega) k (by omega) (by omega)).1
    refine row_free' L kQ (by omega) (by omega) low right left (fun k0 => ?_) (fun k1 => ?_) dir
    · refine end_loose (b := false) c0 (by simp [k0]) low ?_
      have e : pt j z (k:ℤ) = endOf j z false := by unfold endOf; simp [k0]
      have key : Ext.onAt j (pt j z (k:ℤ)) false a 1 (m₀+i) → rowAge j z a (k:ℤ) (m₀+i) ≤
          Ext.ageAt j (pt j z (k:ℤ)) false a 1 (m₀+i) := by rw [e]; exact a0 k0
      exact key
    · refine end_loose (b := true) c0 (by simp only [ite_true]; omega) low ?_
      have e : pt j z (k:ℤ) = endOf j z true := by unfold endOf; simp only [ite_true]; congr 1; omega
      have key : Ext.onAt j (pt j z (k:ℤ)) true a 1 (m₀+i) → rowAge j z a (k:ℤ) (m₀+i) ≤
          Ext.ageAt j (pt j z (k:ℤ)) true a 1 (m₀+i) := by rw [e]; exact a1 k1
      exact key
  · have C := Ext.strip (D := b) (o := endOf j z b) (a := a+(m₀+S)) (N := N-(m₀+S)) fun k kQ => (sites b k kQ).shift (by omega)
    rw [show N-m₀-S = N-(m₀+S) by omega]
    have e1 : (fun m n => Ext.onAt j (endOf j z b) b a m (m₀+(S+n))) = Ext.onAt j (endOf j z b) b (a+(m₀+S)) := by
      funext m n
      unfold Ext.onAt
      rw [Ext.shift_date,Nat.add_assoc]
    have e2 : (fun m n => Ext.ageAt j (endOf j z b) b a m (m₀+(S+n))) = Ext.ageAt j (endOf j z b) b (a+(m₀+S)) := by
      funext m n
      unfold Ext.ageAt
      rw [Ext.shift_date,Nat.add_assoc]
    rw [e1,e2]
    exact ⟨_,_,_,_,C⟩
  · have e : Ext.spot j (endOf j z b) b ((0:ℕ):ℤ) = pt j z ((if b then j.s.Q-1 else 0 : ℕ):ℤ) := by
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

theorem Lined.later (L : Lined j z a m₀ N) (r : ℕ) : Lined j z a (m₀+r) N :=
  ⟨fun i h => L.row i (by omega),fun i h => L.cut i (by omega)⟩

/-- `row_climbs` for a record in which no counter is spoiled. -/
theorem Window.row_climbs_fresh (W : Window j z a N) (L : Lined j z a m₀ N) (early : highN j.s ≤ m₀)
    (fresh : ∀ k : ℕ, k < j.s.Q → ∀ i, m₀ ≤ i → i ≤ N → rowLeft j z a (k:ℤ) i ≤ 132)
    (sites : ∀ b, ∀ k : ℕ, k ≤ j.s.Q+1 → Ext.Site j (Ext.spot j (endOf j z b) b (k:ℤ)) a N) {A k n : ℕ} (AU : 1+A < j.s.U)
    (kQ : k < j.s.Q) (late : m₀+(132*A+1550*j.s.Q+1299)*highN j.s ≤ n) (nN : n ≤ N) : 1+A ≤ rowAge j z a k n := by
  have Q3 : 210 ≤ j.s.Q := (stages j.s).1
  have g1 : ∀ k, k < j.s.Q → gap (j.s.Q/2) k ≤ j.s.Q := fun k h => by unfold gap; omega
  have slackle : ∀ A, Kept132.slack j.s.Q A ≤ 2+670*j.s.Q := fun A => by
    unfold Kept132.slack
    have := min_le_right (A-1) j.s.Q
    omega
  have eN : (132*A+1550*j.s.Q+1299)*highN j.s =
      (66*j.s.Q+1100)*highN j.s+(132*1+736*j.s.Q+2)*highN j.s+(132*A+66*j.s.Q+(2+670*j.s.Q))*highN j.s+
        (12*j.s.Q+63)*highN j.s := by ring
  have R := W.clocked L early (by omega) fresh sites
  -- the row has age 1
  have one : ∀ k, k < j.s.Q → ∀ n, (66*j.s.Q+1100)*highN j.s ≤ n → n ≤ N-m₀ → 1 ≤ rowAge j z a k (m₀+n) := fun k kQ n lo hi =>
    R.first_age (by omega) (by omega) (by omega) k kQ n ((Nat.mul_le_mul_right _ (by have := g1 k kQ; omega)).trans lo) hi
  -- the arms have age 1
  have arms : ∀ b m n, (66*j.s.Q+1100)*highN j.s+(132*1+736*j.s.Q+2)*highN j.s ≤ n → n ≤ N-m₀ →
      Ext.onAt j (endOf j z b) b a m (m₀+n) → 1 ≤ Ext.ageAt j (endOf j z b) b a m (m₀+n) := by
    intro b m n lo hi on
    have far := Ext.wing_far on.1
    rw [on.2] at far
    obtain ⟨owe,rt,old',l',C⟩ := R.arm b ((66*j.s.Q+1100)*highN j.s) (by omega)
    have key := C.climbs_paced (B0 := 0) (fun _ _ _ _ => Nat.zero_le _) 1 (by have := (stages j.s).2; omega) (fun A' n' A1 _ nN' _ => by
      rw [R.root b _ (by omega)]
      have := one (if b then j.s.Q-1 else 0) (by split <;> omega) ((66*j.s.Q+1100)*highN j.s+n') (by omega) (by omega)
      omega) m (by omega) (by omega) (n-(66*j.s.Q+1100)*highN j.s) (by
        have : due j.s.Q 1 m*highN j.s ≤ (132*1+736*j.s.Q+2)*highN j.s := Nat.mul_le_mul_right _ (by
          unfold due
          have := min_le_right (1+m-1) j.s.Q
          omega)
        omega) (by omega)
    rw [show (66*j.s.Q+1100)*highN j.s+(n-(66*j.s.Q+1100)*highN j.s) = n by omega] at key
    simpa using key on
  -- the second record
  generalize eF : (66*j.s.Q+1100)*highN j.s+(132*1+736*j.s.Q+2)*highN j.s = F at *
  have R' := W.clocked (L.later F) (by omega) (by omega) (fun k kQ i x y => fresh k kQ i (by omega) y) sites
  have fin := R'.climbs (B0 := 1) (by omega) le_rfl (fun k n kQ nN => by
      rw [Nat.add_assoc]
      exact one k kQ _ (by omega) (by omega)) (fun b m n nN on => by
      rw [Nat.add_assoc] at on ⊢
      exact arms b m _ (by omega) (by omega) on) A AU k kQ (n-(m₀+F)) (by
        have : (132*A+66*gap (j.s.Q/2) k+Kept132.slack j.s.Q A)*highN j.s ≤ (132*A+66*j.s.Q+(2+670*j.s.Q))*highN j.s :=
          Nat.mul_le_mul_right _ (by have := g1 k kQ; have := slackle A; omega)
        omega) (by omega)
  rw [show m₀+F+(n-(m₀+F)) = n by omega] at fin
  exact fin

/-- **The ages of a row climb.** From (132·A+1550·Q+1300)·highN dates after the start of the record on, each pitch of the row has
age A+1 or more. No condition on the surroundings of the row besides clean sites. -/
theorem Window.row_climbs (W : Window j z a N) (L : Lined j z a m₀ N) (early : highN j.s ≤ m₀)
    (sites : ∀ b, ∀ k : ℕ, k ≤ j.s.Q+1 → Ext.Site j (Ext.spot j (endOf j z b) b (k:ℤ)) a N) {A k n : ℕ} (AU : 1+A < j.s.U)
    (kQ : k < j.s.Q) (late : m₀+(132*A+1550*j.s.Q+1300)*highN j.s ≤ n) (nN : n ≤ N) : 1+A ≤ rowAge j z a k n := by
  have e : (132*A+1550*j.s.Q+1300)*highN j.s = highN j.s+(132*A+1550*j.s.Q+1299)*highN j.s := by ring
  exact W.row_climbs_fresh (L.later (highN j.s)) (by omega)
    (fun k kQ i x y => W.row_fresh L early (by omega) (by omega) x y) sites AU kQ (by omega) nN

end
end Gacs.Paper.SteadyBirth
