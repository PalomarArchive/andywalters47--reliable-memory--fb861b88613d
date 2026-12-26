module

public import Cont.Erode

/-! **An arm without a root.** Up to the age `stopAt` the inner side of an arm cell is not covered by its own rule, so the cell needs
an inner sibling, and its order came from there too. So once the root is gone, the arm goes from the root outward, 801 upper dwells for
each pitch, except for cells near or above the age `stopAt`; those end their period soon. `shortlife` is the sum of the two. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Ext
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {x o y : ℤ} {a N n m r g : ℕ} {t : Time} {D : Bool}

/-- **An arm cell which is not old has an inner sibling.** Over 266 upper dwells. -/
theorem Site.inner_partner (S : Site j x a N) (mn : m+266*highN j.s ≤ n) (nN : n ≤ N)
    (all : ∀ i, m ≤ i → i ≤ n → wing j x D (date a i)) (past : ∀ i, m ≤ i → i ≤ n → ageOf j x (date a i) ≤ stopAt j.s) :
    ∃ i, m ≤ i ∧ i ≤ n ∧ siblings (atCell j.A ⟨x,date a i⟩) (atCell j.A ⟨Gap15.near j.A x (!D),date a i⟩) (!D) := by
  have alls : ∀ i, m ≤ i → i ≤ n → arm j x (date a i) := fun i x y => wing_arm (all i x y)
  obtain ⟨t,lo,hi,no⟩ := (actualPurge j).interrupt (S.checks nN alls) (by
    change date a m+266*((highN j.s:ℕ):Time) ≤ date a n
    unfold date
    exact_mod_cast (by omega : a+m+266*highN j.s ≤ a+n))
  obtain ⟨i,mi,iN,_,s⟩ := grid_of (j := j) lo hi
  refine ⟨i,mi,iN,?_⟩
  have on := alls i mi iN
  have age := past i mi iN
  have st : atCell j.A ⟨x,t⟩ = atCell j.A ⟨x,date a i⟩ := by unfold atCell; rw [s]
  have st' : atCell j.A ⟨Gap15.near j.A x (!D),t⟩ = atCell j.A ⟨Gap15.near j.A x (!D),date a i⟩ := by unfold atCell; rw [s]
  have wg : (atCell j.A ⟨x,date a i⟩).kind.extension D := all i mi iN
  have bare : ¬protectedNow (neighborsAt j.A x t).center (!D) := by
    change ¬protectedNow (atCell j.A ⟨x,t⟩) (!D)
    rw [st]
    have a2 : (atCell j.A ⟨x,date a i⟩).age.val ≤ stopAt j.s := age
    rintro (⟨h,_⟩|⟨h,_⟩|⟨_,h,_⟩|⟨h,_⟩)
    · exact on.2 h
    · rcases wg with e|e <;> rw [e] at h <;> rcases h with h|h <;> cases D <;> simp at h
    · exact a2.not_gt h
    · exact wing_ng (all i mi iN) h
  have cover : supportsAt (neighborsAt j.A x t) (!D) := by
    by_contra off
    refine no ⟨!D,⟨?_,off,bare⟩,.inr (.inl ?_)⟩
    · change (atCell j.A ⟨x,t⟩).kind.live
      rw [st]; exact on.1
    · change (atCell j.A ⟨x,t⟩).kind ≠ .member
      rw [st]; exact on.2
  have kin := (Locus.contact cover).1
  change siblings (atCell j.A ⟨x,t⟩) (atCell j.A ⟨Gap15.near j.A x (!D),t⟩) (!D) at kin
  rwa [st,st'] at kin

/-- A sibling of an arm cell of age zero across the cut is no member. -/
theorem cross_old {s : Level} {c y : Thirteen.Cell s} {dir : Bool} (q : 1 ≤ s.Q) (wc : c.kind.extension D)
    (lc : Twelve.legal c.toHead) (ly : Twelve.legal y.toHead) (low : c.age.val+1 < s.U) (h : splitWork c y dir) :
    y.kind ≠ .member ∧ y.age.val+1 = s.U := by
  have kc := wing_away wc lc
  have dc := dist_away q c D (by omega)
  have yl := y.age.isLt
  obtain ⟨_,cross,_,_⟩ := h
  rcases cross with ⟨a,l⟩|⟨a,l⟩ <;> unfold Thirteen.cutPair at l
  · refine ⟨fun mem => ?_,by omega⟩
    have law : (0:ℤ) ≤ y.addr ∧ (y.addr:ℤ) < s.Q := by
      have l := ly
      unfold Twelve.legal at l
      rw [mem] at l
      exact l
    unfold Thirteen.ahead at a
    rw [dc] at a
    unfold centerDist center at a
    rcases abs_cases ((y.addr.val:ℤ)-(s.Q:ℤ)/2) with ⟨e1,_⟩|⟨e1,_⟩ <;> rw [e1] at a <;>
      cases D <;> simp only [Bool.false_eq_true,ite_false,ite_true] at a <;> omega
  · omega

/-- **The arm goes from its root outward.** -/
theorem unrooted (sites : ∀ k : ℕ, k ≤ j.s.Q+1 → Site j (spot j o D (k:ℤ)) a N) (noroot : ∀ n, r ≤ n → n ≤ N → ¬rootAt j o D a n)
    (sU : stopAt j.s+1 < j.s.U) (k : ℕ) :
    ∀ n, n ≤ N → r+k*(801*highN j.s) ≤ n → onAt j o D a k n → stopAt j.s < ageAt j o D a k n+k := by
  have H1 : 1 ≤ highN j.s := by have := low_pos j.s; have := low_high j.s; omega
  induction k with
  | zero => intro n _ _ h; exact ((strip sites).zero n h).elim
  | succ k ih =>
    intro n nN late h
    rw [Nat.add_mul,Nat.one_mul] at late
    by_contra young
    have S : Site j (spot j o D ((k+1:ℕ):ℤ)) a N := sites (k+1) (by have := (wing_far h.1).2; have := h.2; omega)
    obtain ⟨f,fn,all,st⟩ := run_start (P := fun i => wing j (spot j o D ((k+1:ℕ):ℤ)) D (date a i)) h.1
    have held : ∀ i, f ≤ i → i ≤ n → onAt j o D a (k+1) i ∧ ageAt j o D a (k+1) i ≤ ageAt j o D a (k+1) n := by
      intro i x y
      have e := S.keeps y nN fun q u v => wing_arm (all q (by omega) v)
      have e' : (j.data (spot j o D ((k+1:ℕ):ℤ)) (date a i)).repair.addr.val =
        (j.data (spot j o D ((k+1:ℕ):ℤ)) (date a n)).repair.addr.val := e.1
      exact ⟨⟨all i x y,by rw [e']; exact h.2⟩,e.2⟩
    -- a window of 266 upper dwells shows an old cell at the inner pitch
    have view : ∀ m, f ≤ m → r+k*(801*highN j.s) ≤ m → m+266*highN j.s ≤ n →
        ∃ i, m ≤ i ∧ i ≤ m+266*highN j.s ∧ oldIn j o D a k i := by
      intro m fm rm mn
      obtain ⟨i,mi,iN,sib⟩ := S.inner_partner (m := m) (n := m+266*highN j.s) le_rfl (by omega)
        (fun i x y => all i (by omega) (by omega)) fun i x y => by
          have := (held i (by omega) (by omega)).2
          unfold ageAt at *
          omega
      obtain ⟨on,ag⟩ := held i (by omega) (by omega)
      refine ⟨i,mi,iN,?_⟩
      rw [spot_in (by omega),Nat.add_sub_cancel] at sib
      have sib' : siblings (j.data (spot j o D ((k+1:ℕ):ℤ)) (date a i)).repair.toCell
        (j.data (spot j o D (k:ℤ)) (date a i)).repair.toCell (!D) := sib
      have top : ageAt j o D a (k+1) i+1 < j.s.U := by omega
      obtain ⟨_,live,w,_,_⟩ := id sib'
      rcases w with ⟨l,z,e,_,_⟩|cut
      · exfalso
        have ng : (j.data (spot j o D (k:ℤ)) (date a i)).kind ≠ .germ := fun g => wing_ng (all i (by omega) (by omega)) (e.mpr g)
        have lay : ageAt j o D a k i ≤ ageAt j o D a (k+1) i+1 := by
          change (j.data (spot j o D (k:ℤ)) (date a i)).repair.age.val ≤
            (j.data (spot j o D ((k+1:ℕ):ℤ)) (date a i)).repair.age.val+1
          rcases l with ⟨_,l⟩|⟨_,l⟩ <;> unfold Thirteen.layer at l <;> omega
        have st' := away_step (s := j.s) D (!D) (j.data (spot j o D ((k+1:ℕ):ℤ)) (date a i)).repair.addr.val
        rw [←z,on.2,ite_eq_right (by cases D <;> simp)] at st'
        have kin := kin_at (D := D) live ng (by omega)
        rcases Nat.eq_zero_or_pos k with rfl|k1
        · exact noroot i (by omega) (by omega) (kin.2 (by omega))
        · have := ih i (by omega) (by omega) ⟨kin.1 (by omega),by omega⟩
          omega
      · have q1 : 1 ≤ j.s.Q := by have := two_le j; omega
        have c := cross_old (D := D) q1 on.1 (j.data _ _).core.property (j.data _ _).core.property top cut
        have kQ : k ≤ j.s.Q+1 := by have := (wing_far on.1).2; have := on.2; omega
        exact ⟨kQ,by unfold oldAt; exact ⟨⟨live,c.1⟩,c.2⟩⟩
    by_cases long : f+800*highN j.s ≤ n
    · -- it stood all along: two old cells too far apart
      obtain ⟨i1,a1,b1,o1⟩ := view (n-800*highN j.s) (by omega) (by omega) (by omega)
      obtain ⟨i2,a2,b2,o2⟩ := view (n-266*highN j.s) (by omega) (by omega) (by omega)
      exact (strip sites).short k i1 i2 o1 (by omega) (by omega) (by omega) o2
    · -- it was written in the window: the writer
      have f1 : 1 ≤ f := by
        by_contra f0
        omega
      have off := st.resolve_left (by omega)
      have b := (strip sites).born (k+1) (f-1) (by omega) (by omega) (by omega) (fun q => off q.1)
        (by rw [Nat.sub_add_cancel f1]; exact (held f le_rfl fn).1)
      rw [Nat.sub_add_cancel f1,Nat.add_sub_cancel] at b
      obtain ⟨_,i,i1,i2,who,same⟩ := b
      have ag := (held f le_rfl fn).2
      rcases who with on|⟨k0,rt⟩
      · have := ih i (by omega) (by omega) on
        omega
      · exact noroot i (by omega) (by omega) rt

/-- The dates after which an arm without a root is gone. -/
def shortlife (j : Stage p d) : ℕ :=
  j.s.Q*(801*highN j.s)+(due j.s.Q (j.s.U-1-(stopAt j.s-j.s.Q+1)) j.s.Q*highN j.s+264*(j.s.Q*highN j.s)+267*highN j.s)

/-- **Without a root the arm is gone after `shortlife`.** -/
theorem extinct_short (sites : ∀ k : ℕ, k ≤ j.s.Q+1 → Site j (spot j o D (k:ℤ)) a N)
    (noroot : ∀ n, r ≤ n → n ≤ N → ¬rootAt j o D a n) (m1 : 1 ≤ m) (mQ : m ≤ j.s.Q) (late : r+shortlife j ≤ n) (nN : n ≤ N) :
    ¬onAt j o D a m n := by
  have F := (sites 0 (Nat.zero_le _)).fund
  have rm := room F
  have cut := F.fit.2
  have c : shrinkAges = 10200000000 := rfl
  have q := (Twelve.stages j.s).1
  rw [c] at cut
  have gs : growAt j.s ≤ stopAt j.s := Nat.sub_le _ _
  unfold shortlife at late
  obtain ⟨r',e⟩ : ∃ r', r' = r+j.s.Q*(801*highN j.s) := ⟨_,rfl⟩
  have key := extinct_from (j := j) (o := o) (D := D) (a := a+r') (N := N-r') (m := m) (n := n-r') (B0 := stopAt j.s-j.s.Q+1)
    (fun k h => (sites k h).shift (by omega))
    (fun k i iN h => by
      have h' : onAt j o D a k (r'+i) := by unfold onAt at h ⊢; rwa [shift_date] at h
      have kQ : k ≤ j.s.Q := by have := (wing_far h'.1).2; have := h'.2; omega
      have := unrooted sites noroot (by omega) k (r'+i) (by omega)
        (by have := Nat.mul_le_mul_right (801*highN j.s) kQ; omega) h'
      have e' : ageAt j o D (a+r') k i = ageAt j o D a k (r'+i) := by unfold ageAt; rw [shift_date]
      omega)
    (fun A i _ _ iN z => (noroot (r'+i) (by omega) (by omega) (by
      unfold rootAt at z ⊢
      rw [shift_date] at z
      exact z)).elim) (by omega) m1 mQ (by omega) (by omega)
  intro h
  refine key ?_
  unfold onAt at h ⊢
  rw [shift_date,Nat.add_sub_cancel' (by omega)]
  exact h

end
end Gacs.Paper.SteadyBirth.Ext
