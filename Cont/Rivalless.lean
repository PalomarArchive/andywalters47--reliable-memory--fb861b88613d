module

public import Cont.Rivalinner

/-! **Nothing grows to the right over the target, or from the body beside it**, on dry ground when the base x+B' keeps bidding and no base near x
stands. A growth cell to the right belongs to the arm of a full flagged row w (`Clean.rival_arm`). For w within a body of x the base is bare
(`Wideland.gone`), and for w up to two bodies left of x the row would make its own target stand (`Wideland.rival_inner`). -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control Kept132
open Gacs.Paper.Frontier.Stage.Pending Gacs.Paper.Frontier.Stage.Ballot Gacs.Paper.Frontier.WorkBand Gacs.Paper.Frontier.WorkBand.Cycle
open scoped Classical ENNReal
noncomputable section

/-- The base of an arm cell to the right. -/
theorem arm_base {p : Design} {d : ℝ} {j : Stage p d} {y : ℤ} {a n : ℕ} (w : Ext.wing j y true (date a n)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ j.s.Q ∧ ((j.data y (date a n)).repair.addr.val:ℤ) = (j.s.Q:ℤ)-1+k ∧
      Ext.spot j (endOf j (y-((j.s.Q:ℤ)-1+k)*j.s.B) true) true (k:ℤ) = y ∧
      Ext.onAt j (endOf j (y-((j.s.Q:ℤ)-1+k)*j.s.B) true) true a k n := by
  obtain ⟨h1,h2⟩ := Ext.wing_far w
  obtain ⟨k,hk⟩ : ∃ k : ℕ, (k:ℤ) = away j.s true (j.data y (date a n)).repair.addr.val := ⟨_,Int.toNat_of_nonneg (by omega)⟩
  have ad : ((j.data y (date a n)).repair.addr.val:ℤ) = (j.s.Q:ℤ)-1+k := by
    rw [hk]; unfold away; simp
  have sp : Ext.spot j (endOf j (y-((j.s.Q:ℤ)-1+k)*j.s.B) true) true (k:ℤ) = y := by
    show pt j (pt j (y-((j.s.Q:ℤ)-1+k)*j.s.B) ((j.s.Q:ℤ)-1)) (1*(k:ℤ)) = y
    unfold pt; ring
  exact ⟨k,by omega,by omega,ad,sp,by rw [sp]; exact w,by rw [sp]; exact hk.symm⟩

variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {x z o w y : ℤ} {A lo : Time} {a N T r₀ F E : ℕ}

/-- The dates from the bareness until no row near the target sends to the right. -/
def rivalN (j : Stage (Assembly.receiver.design g) g.val) : ℕ := bareN j+earlyN j+4000*(j.s.Q*highN j.s)

theorem Wideland.no_row (S : Wideland j x A lo a N T r₀ F E) (L : Law j.s j.M) (cell : L.cell = j.cell)
    (bids : ∀ t, A ≤ t → t ≤ A+2*j.s.next.high → bidsAt j (x+(j.s.next.B:ℤ)) true t)
    (un : ∀ z, |z-x| < (j.s.next.B:ℤ) → ∀ t, A ≤ t → t ≤ A+2*j.s.next.high → ¬standing j.r j.h z t)
    (w0 : x-2*(j.s.next.B:ℤ) < w) (w1 : w < x+(j.s.next.B:ℤ)) {n q m i : ℕ} (low : F+rivalN j ≤ n)
    (high : n+earlyN j+7000000001000*(j.s.Q*highN j.s) ≤ E) (nq : n ≤ q+bareN j) (qn : q ≤ n) (c : casts j w a true q m i) : False := by
  have B := wide_body j
  obtain ⟨s1,s2,s3,s4,s5,s6,s7,s8,s9⟩ := S.sizes
  have fr : rivalN j = bareN j+earlyN j+4000*(j.s.Q*highN j.s) := rfl
  have wu : warmup j = 50*highN j.s := rfl
  have c' := c
  obtain ⟨⟨_,mq,qi,_,_,b,_⟩,iq,_⟩ := c'
  rcases le_or_gt w (x-(j.s.next.B:ℤ)) with h|h
  · exact S.rival_inner L cell bids un w0 h c (by omega) (by omega)
  · have near : |w-x| < (j.s.next.B:ℤ) := by rw [abs_lt]; constructor <;> linarith
    have br := S.empty w near i (by omega) (by omega)
    have wh := whole_of_cohort (b.strip.rows (date a i) ⟨date_le.mpr (by omega),le_rfl⟩).cohort
    have two := (stages j.s).1
    exact br 0 ((whole.upright wh) 0 le_rfl (by omega))

/-- No arm cell to the right of a row near the target. -/
theorem Wideland.no_growth (S : Wideland j x A lo a N T r₀ F E) (L : Law j.s j.M) (cell : L.cell = j.cell)
    (bids : ∀ t, A ≤ t → t ≤ A+2*j.s.next.high → bidsAt j (x+(j.s.next.B:ℤ)) true t)
    (un : ∀ z, |z-x| < (j.s.next.B:ℤ) → ∀ t, A ≤ t → t ≤ A+2*j.s.next.high → ¬standing j.r j.h z t)
    (w0 : x-2*(j.s.next.B:ℤ) < w) (w1 : w < x+(j.s.next.B:ℤ)) {n k : ℕ} (low : F+rivalN j ≤ n)
    (high : n+earlyN j+7000000001000*(j.s.Q*highN j.s) ≤ E) (on : Ext.onAt j (endOf j w true) true a k n)
    (gr : (j.data (Ext.spot j (endOf j w true) true (k:ℤ)) (date a n)).kind = .growth true) : False := by
  have B := wide_body j
  obtain ⟨s1,s2,s3,s4,s5,s6,s7,s8,s9⟩ := S.sizes
  have ro := S.room
  have fl : fallN j = endN j+3*highN j.s+Window.seekN j := rfl
  have od := S.order
  have lg := S.long
  have ti : tidyN j r₀ = r₀+(bareN j+1000*(j.s.Q*highN j.s))+shortN j+3000*(j.s.Q*highN j.s) := rfl
  have fr : rivalN j = bareN j+earlyN j+4000*(j.s.Q*highN j.s) := rfl
  have cv : convN j = bareN j+1000*(j.s.Q*highN j.s) := rfl
  have C : Clean j w a N := S.D.clean (by linarith) (by linarith)
  obtain ⟨q,m,i,h1,h2,c⟩ := C.rival_arm g (S.D.arms (by linarith) (by linarith)) S.K S.R S.LO S.wide (S.D.band (by linarith) (by linarith))
    (le_trans (by gcongr; norm_num) S.D.start) (n := n) (by omega) (by omega) on gr
  exact S.no_row L cell bids un w0 w1 low high h1 h2 c

/-- **Nothing strong to the right over the target and the body right of it.** -/
theorem Wideland.still (S : Wideland j x A lo a N T r₀ F E) (L : Law j.s j.M) (cell : L.cell = j.cell)
    (bids : ∀ t, A ≤ t → t ≤ A+2*j.s.next.high → bidsAt j (x+(j.s.next.B:ℤ)) true t)
    (un : ∀ z, |z-x| < (j.s.next.B:ℤ) → ∀ t, A ≤ t → t ≤ A+2*j.s.next.high → ¬standing j.r j.h z t)
    (y0 : x-j.s.B < y) (y1 : y < x+(j.s.next.B:ℤ)) {n : ℕ} (low : F+rivalN j ≤ n)
    (high : n+earlyN j+7000000001000*(j.s.Q*highN j.s) ≤ E) : Meek j y (date a n) := by
  have B := wide_body j
  have two := (stages j.s).1
  obtain ⟨s1,s2,s3,s4,s5,s6,s7,s8,s9⟩ := S.sizes
  have ro := S.room
  have fr : rivalN j = bareN j+earlyN j+4000*(j.s.Q*highN j.s) := rfl
  have place : ∀ k : ℕ, 1 ≤ k → k ≤ j.s.Q → x-2*(j.s.next.B:ℤ) < y-((j.s.Q:ℤ)-1+k)*j.s.B ∧ y-((j.s.Q:ℤ)-1+k)*j.s.B < x+(j.s.next.B:ℤ) := by
    intro k k1 kQ
    have h1 : (1:ℤ)*j.s.B ≤ (k:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast k1) B.1.le
    have h2 : (k:ℤ)*j.s.B ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast kQ) B.1.le
    have e : ((j.s.Q:ℤ)-1+k)*j.s.B = (j.s.Q:ℤ)*j.s.B-j.s.B+k*j.s.B := by ring
    rw [e,B.2.2]
    constructor <;> linarith [B.1,B.2.1,B.2.2]
  have grown : (j.data y (date a n)).kind ≠ .growth true := fun gr => by
    obtain ⟨k,k1,kQ,_,sp,on⟩ := arm_base (j := j) (y := y) (a := a) (n := n) (.inr gr)
    have h := place k k1 kQ
    exact S.no_growth L cell bids un h.1 h.2 low high on (by rw [sp]; exact gr)
  refine ⟨grown,fun ch ⟨_,lo',_⟩ => ?_⟩
  obtain ⟨k,k1,kQ,_,sp,on⟩ := arm_base (j := j) (y := y) (a := a) (n := n) (.inl ch)
  have h := place k k1 kQ
  have h0 : 0 < j.s.high := by rw [← high_cast]; exact_mod_cast s2
  have gr := (S.D.clean (z := y-((j.s.Q:ℤ)-1+k)*j.s.B) (by linarith) (by linarith)).channels (D := true) (S.D.arms (by linarith) (by linarith))
    (S.D.rim (by linarith) (by linarith)) (lt_of_lt_of_le (by gcongr; exact lt_mul_of_one_lt_left h0 (by norm_num)) S.D.start) S.K S.wide (n := n) (by omega) (by omega) on (by
      unfold Ext.ageAt
      rw [sp]
      exact (Nat.sub_le _ _).trans_lt lo')
  rw [sp] at gr
  exact grown gr

/-- **No growth wish to the right from the body beside the target.** -/
theorem Wideland.nearby (S : Wideland j x A lo a N T r₀ F E) (L : Law j.s j.M) (cell : L.cell = j.cell)
    (bids : ∀ t, A ≤ t → t ≤ A+2*j.s.next.high → bidsAt j (x+(j.s.next.B:ℤ)) true t)
    (un : ∀ z, |z-x| < (j.s.next.B:ℤ) → ∀ t, A ≤ t → t ≤ A+2*j.s.next.high → ¬standing j.r j.h z t)
    (y0 : x-2*j.s.B < y) (y1 : y ≤ x-j.s.B) {n : ℕ} (low : F+rivalN j ≤ n)
    (high : n+earlyN j+7000000001000*(j.s.Q*highN j.s) ≤ E) : ¬growingTo (j.readControl y (date a n)) true := by
  have B := wide_body j
  have two := (stages j.s).1
  obtain ⟨s1,s2,s3,s4,s5,s6,s7,s8,s9⟩ := S.sizes
  have ro := S.room
  have fl : fallN j = endN j+3*highN j.s+Window.seekN j := rfl
  have od := S.order
  have lg := S.long
  have ti : tidyN j r₀ = r₀+(bareN j+1000*(j.s.Q*highN j.s))+shortN j+3000*(j.s.Q*highN j.s) := rfl
  have fr : rivalN j = bareN j+earlyN j+4000*(j.s.Q*highN j.s) := rfl
  have cv : convN j = bareN j+1000*(j.s.Q*highN j.s) := rfl
  have h0 : 0 < j.s.high := by rw [← high_cast]; exact_mod_cast s2
  rintro ⟨g1,g2,g3,_,g4,_⟩
  rcases g4 with ⟨ext,ne,_⟩|⟨ad,mem⟩
  · obtain ⟨k,k1,kQ,ad,sp,on⟩ := arm_base (j := j) (y := y) (a := a) (n := n) ext
    have kl : k ≠ j.s.Q := by
      rintro rfl
      refine ne ?_
      unfold endCell index
      change ((j.data y (date a n)).repair.addr.val:ℤ)%(j.s.Q:ℤ) = (j.s.Q:ℤ)-1
      rw [ad,show (j.s.Q:ℤ)-1+j.s.Q = (j.s.Q:ℤ)-1+j.s.Q*1 by ring,Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have h1 : (1:ℤ)*j.s.B ≤ (k:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast k1) B.1.le
    have h2 : (k:ℤ)*j.s.B ≤ ((j.s.Q:ℤ)-1)*j.s.B := mul_le_mul_of_nonneg_right (by omega) B.1.le
    have e : ((j.s.Q:ℤ)-1+k)*j.s.B = (j.s.Q:ℤ)*j.s.B-j.s.B+k*j.s.B := by ring
    have e' : ((j.s.Q:ℤ)-1)*j.s.B = (j.s.Q:ℤ)*j.s.B-j.s.B := by ring
    have w0 : x-2*(j.s.next.B:ℤ) < y-((j.s.Q:ℤ)-1+k)*j.s.B := by rw [e,B.2.2]; linarith
    have w1 : y-((j.s.Q:ℤ)-1+k)*j.s.B < x+(j.s.next.B:ℤ) := by rw [e]; linarith [B.1,B.2.1,B.2.2]
    have gr := (S.D.clean (z := y-((j.s.Q:ℤ)-1+k)*j.s.B) (by linarith) (by linarith)).channels (D := true) (S.D.arms (by linarith) (by linarith))
      (S.D.rim (by linarith) (by linarith)) (lt_of_lt_of_le (by gcongr; exact lt_mul_of_one_lt_left h0 (by norm_num)) S.D.start) S.K S.wide (n := n) (by omega) (by omega) on (by
        unfold Ext.ageAt
        rw [sp]
        exact (Nat.sub_le _ _).trans_lt g1)
    exact S.no_growth L cell bids un w0 w1 low high on gr
  · obtain ⟨r,r0,rQ,c,ep,ad'⟩ := claim_of (j := j) (y := y) (t := date a n) mem
    have hr : r = (j.s.Q:ℤ)-1 := ad'.symm.trans ad
    have e' : ((j.s.Q:ℤ)-1)*j.s.B = (j.s.Q:ℤ)*j.s.B-j.s.B := by ring
    have w0 : x-2*(j.s.next.B:ℤ) < y-r*j.s.B := by rw [hr,e',B.2.2]; linarith [B.1,B.2.1,B.2.2]
    have w1 : y-r*j.s.B < x+(j.s.next.B:ℤ) := by rw [hr,e']; linarith [B.1,B.2.1,B.2.2]
    have ee : endAddr j.s true = r := by rw [hr]; rfl
    obtain ⟨m,i,cs,_⟩ := (S.D.clean (z := y-r*j.s.B) (by linarith) (by linarith)).rival_root g (D := true) (S.D.arms (by linarith) (by linarith)) S.K S.R S.LO S.wide
      (S.D.band (by linarith) (by linarith)) (le_trans (by gcongr; norm_num) S.D.start) (n := n) (by omega)
      ((S.opened (z := y-r*j.s.B) (by linarith [B.1]) (by linarith)).imp (fun h => by omega) fun h i k => h _ (date_le.mpr k)) (by omega)
      (by rw [ee]; exact c) (by rw [ee]; unfold rowAge; rw [ep]; exact g1) (by rw [ee]; unfold rowAge; rw [ep]; exact g2) (by rw [ee,ep]; exact g3)
    exact S.no_row L cell bids un w0 w1 low high (by omega) le_rfl cs

end
end Gacs.Paper.SteadyBirth
