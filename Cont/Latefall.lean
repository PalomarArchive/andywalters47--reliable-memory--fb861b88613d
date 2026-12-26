module

public import Cont.Retired5
public import Cont.Armless
public import Cont.Budget

/-! **The end of a retired row, counted from the end of its stretch.** `stretch_retires` counts from the low start of the row, one
upper period. At the end of the stretch every age of the row is already above `stopAt`, and the arms are as old; so what is left is
the shrink reserve, 1.35·10¹² dwells for each pitch, whatever the start was. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15
open Stage.Pending Stage.Ballot WorkBand WorkBand.Cycle
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z : ℤ} {a N m m₀ T : ℕ} {lo hi : Time}

/-- Dates from an age above `stopAt` to the last age of every pitch. -/
def endN (j : Stage p d) : ℕ := (1346400002000*j.s.Q)*highN j.s

/-- **A row above `stopAt` is at its last age after `endN` dates.** -/
theorem Window.row_climbs_late (W : Window j z a N) (L : Lined j z a m₀ N) (early : highN j.s ≤ m₀) (big : 200000000000000*j.s.Q ≤ j.s.U)
    (sites : ∀ b, ∀ k : ℕ, k ≤ j.s.Q+1 → Ext.Site j (Ext.spot j (endOf j z b) b (k:ℤ)) a N)
    (top : ∀ k : ℕ, k < j.s.Q → stopAt j.s < rowAge j z a k m₀) {k n : ℕ}
    (kQ : k < j.s.Q) (late : m₀+endN j ≤ n) (nN : n ≤ N) : j.s.U-1 ≤ rowAge j z a k n := by
  have Q3 : 210 ≤ j.s.Q := (stages j.s).1
  have H := highN_pos j
  have eS : stopAt j.s = j.s.U-10200000000*j.s.Q := rfl
  have g1 : ∀ k, k < j.s.Q → gap (j.s.Q/2) k ≤ j.s.Q := fun k h => by unfold gap; omega
  have slackle : ∀ A, Kept132.slack j.s.Q A ≤ 2+670*j.s.Q := fun A => by
    unfold Kept132.slack
    have := min_le_right (A-1) j.s.Q
    omega
  unfold endN at late
  have rows : ∀ k : ℕ, k < j.s.Q → ∀ i, m₀ ≤ i → i ≤ N → stopAt j.s < rowAge j z a k i := fun k kQ i x y =>
    (top k kQ).trans_le (W.row_mono L early (by omega) (by omega) le_rfl x y)
  obtain ⟨F,eF⟩ : ∃ F, F = highN j.s+j.s.Q*(801*highN j.s) := ⟨_,rfl⟩
  have cost : (1346400002000*j.s.Q)*highN j.s = F+(132*(10200000001*j.s.Q)+66*j.s.Q+(2+670*j.s.Q))*highN j.s+
      (331*j.s.Q-3)*highN j.s := by
    obtain ⟨q,hq⟩ : ∃ q, 331*j.s.Q = q+3 := ⟨331*j.s.Q-3,by omega⟩
    rw [eF,hq,Nat.add_sub_cancel]
    have : q*highN j.s+3*highN j.s = 331*j.s.Q*highN j.s := by rw [← Nat.add_mul,← hq]
    have e1 : (1346400002000*j.s.Q)*highN j.s = 1346400001669*(j.s.Q*highN j.s)+331*j.s.Q*highN j.s := by ring
    have e2 : (132*(10200000001*j.s.Q)+66*j.s.Q+(2+670*j.s.Q))*highN j.s = 1346400000868*(j.s.Q*highN j.s)+2*highN j.s := by ring
    have e3 : j.s.Q*(801*highN j.s) = 801*(j.s.Q*highN j.s) := by ring
    rw [e1,e2,e3]
    omega
  have R := W.clocked (L.later F) (by omega) (by omega) (fun k kQ i x y => W.row_fresh L early (by omega) (by omega) (by omega) y) sites
  have arms : ∀ b m n, n ≤ N-(m₀+F) → Ext.onAt j (endOf j z b) b a m (m₀+F+n) →
      stopAt j.s-j.s.Q ≤ Ext.ageAt j (endOf j z b) b a m (m₀+F+n) := by
    intro b m n hn on
    have far := (Ext.wing_far on.1).2
    rw [on.2] at far
    have mQ : m ≤ j.s.Q := by exact_mod_cast far
    have mm := Nat.mul_le_mul_right (801*highN j.s) mQ
    have key := Ext.lagging (r := m₀) (g := stopAt j.s) (sites b) (fun i x y _ => by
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
      exact rows (if b then j.s.Q-1 else 0) (by split <;> omega) i x y) le_rfl (by omega) m (m₀+F+n) (by omega) (by omega) on
    omega
  have fin := R.climbs (B0 := stopAt j.s-j.s.Q) (by omega) (by omega) (fun k n kQ nN => by
      have := rows k kQ (m₀+F+n) (by omega) (by omega)
      omega) arms (j.s.U-1-(stopAt j.s-j.s.Q)) (by omega) k kQ (n-(m₀+F)) (by
        have : (132*(j.s.U-1-(stopAt j.s-j.s.Q))+66*gap (j.s.Q/2) k+Kept132.slack j.s.Q (j.s.U-1-(stopAt j.s-j.s.Q)))*highN j.s ≤
            (132*(10200000001*j.s.Q)+66*j.s.Q+(2+670*j.s.Q))*highN j.s :=
          Nat.mul_le_mul_right _ (by have := g1 k kQ; have := slackle (j.s.U-1-(stopAt j.s-j.s.Q)); omega)
        omega) (by omega)
  rw [show m₀+F+(n-(m₀+F)) = n by omega] at fin
  omega

/-- **The speed limit from the end of the stretch.** -/
theorem brisk_late (W : Window j z a (m₀+T)) (sites : armSites j z a (m₀+T)) (early : highN j.s ≤ m₀) (big : 200000000000000*j.s.Q ≤ j.s.U)
    (top : ∀ k : ℕ, k < j.s.Q → stopAt j.s < rowAge j z a k m₀)
    (cold : Stuck j z a m₀ (m₀+T) → ∀ i, m₀ ≤ i → i ≤ m₀+T → ∀ k : ℤ, 0 ≤ k → k < j.s.Q →
      (j.A.F (j.A.h (pt j z k) (date a i))).frozen.val = 0)
    (long : endN j+2*highN j.s ≤ T) : Brisk j z a m₀ T := by
  intro stuck
  have two := two_le j
  have L : Lined j z a m₀ (m₀+T) := by
    refine ⟨fun i ri iN k k0 kQ => ⟨(stuck i ri iN k k0 kQ).1,cold stuck i ri iN k k0 kQ,.inl (stuck i ri iN k k0 kQ).2.2.1⟩,
      fun i ri iN => .inl fun k k0 kQ => ?_⟩
    have := (stuck i ri iN k k0 kQ).2.2.2
    unfold rowAge
    omega
  have mid : center j.s = ((j.s.Q/2:ℕ):ℤ) := by unfold center; omega
  have cQ : j.s.Q/2 < j.s.Q := by omega
  have crest : ∀ i, m₀+T-2*highN j.s ≤ i → i ≤ m₀+T → rowAge j z a (center j.s) i = j.s.U-1 := by
    intro i lo hi
    have := W.row_climbs_late L early big sites top (k := j.s.Q/2) (n := i) cQ (by omega) hi
    have top : rowAge j z a ((j.s.Q/2:ℕ):ℤ) i < j.s.U := (j.A.F (j.A.h (pt j z _) (date a i))).age.isLt
    rw [mid]
    omega
  have gone := W.served (k := center j.s) (K := 1) (m := m₀+(T-2*highN j.s)) (n := m₀+T) (by rw [mid]; omega)
    (by rw [mid]; omega) isMember isMember_le (by omega) le_rfl
    (fun i mi iN => (stuck i (by omega) iN _ (by rw [mid]; omega) (by rw [mid]; omega)).1.1) (by
    intro i mi iN b s y f
    left
    refine ite_eq_right (fun m' => ?_)
    obtain ⟨c0,lo⟩ := stuck i (by omega) iN (center j.s) (by rw [mid]; omega) (by rw [mid]; omega)
    have cd := cold stuck i (by omega) iN (center j.s) (by rw [mid]; omega) (by rw [mid]; omega)
    have ag := crest i (by omega) iN
    unfold lateOrder member at lo
    unfold rowAge at ag
    have ad : ((j.A.F (j.A.h (pt j z (center j.s)) (date a i))).addr.val:ℤ) = center j.s := c0.2
    rw [← s] at cd lo ag ad
    exact crest_leaves f lo.1 lo.2.1 ag cd ad m')
  have on := (stuck (m₀+T) (by omega) le_rfl (center j.s) (by rw [mid]; omega) (by rw [mid]; omega)).1.1
  have one : isMember (j.data (pt j z (center j.s)) (date a (m₀+T))) = 1 := ite_eq_left on
  omega

/-- At the end of a stretch each age of the row is above `stopAt`. -/
theorem Stretch.top (b : Stretch j z lo hi (j.s.Q/2)) (lh : lo ≤ hi) {k : ℕ} (kQ : k < j.s.Q) : stopAt j.s < heightAt j z k hi := by
  have fund := (Gap15.affordable b.room).fit
  have size := (stages j.s).1
  have pv : j.s.Q/2 < j.s.Q := by omega
  have dist := pitch_distance (s:=j.s) (n:=j.s.Q) (b.strip.rows hi ⟨lh,le_rfl⟩).2.1 kQ (j.s.Q/2)
    pv (by omega) (by omega)
  have late : ¬j.belowAt z (j.s.Q/2) hi := b.late
  unfold belowAt at late
  change (stateRow j.r j.h z hi (j.s.Q/2)).age.val ≤ (stateRow j.r j.h z hi k).age.val+j.s.Q at dist
  change stopAt j.s < (stateRow j.r j.h z hi k).age.val
  have : shrinkAges = 10200000000 := rfl
  have e := fund.2.2
  rw [this] at e
  omega

/-- **A retired row is gone soon after the end of its stretch**: `endN` dates and one settling strip after hi the body is BARE, or a
conversion has taken place after hi. -/
theorem stretch_leaves (C : Clean j z a (highN j.s+(m+1+T+stripN j 0))) (wide : 160000000000000000 ≤ j.s.Q) (big : 200000000000000*j.s.Q ≤ j.s.U)
    (sites : armSites j z (a+highN j.s) (m+1+T)) (b : Stretch j z lo hi (j.s.Q/2)) (paid : lo+(lead j.s:Time)*j.s.high ≤ hi)
    (last : Doom.agreed j z hi) (start : lo ≤ date a 0) (e : date (a+highN j.s) (m+1) = hi)
    (dry : j.rimClear z lo (date (a+highN j.s) (m+1+T))) (safe : j.pitchGuard z lo (date (a+highN j.s) (m+1+T)))
    (old : 2818*highN j.s ≤ m) (long : endN j+2*highN j.s ≤ T) :
    bare j z (date (a+highN j.s) (m+1+T+(highN j.s+Window.seekN j))) ∨
      ∃ h, highN j.s+(m+1) < h ∧ h ≤ highN j.s+(m+1+T+stripN j 0) ∧ hot j z a h := by
  have base := fresh_of_stretch b paid last e
  have H0 : 1 ≤ highN j.s := (low_pos j.s).trans_le (low_high j.s)
  have dt (i : ℕ) : date (a+highN j.s) i = date a 0+j.s.high+(i:Time) := by
    unfold date; push_cast; rw [high_cast]; ring
  have from' (i : ℕ) : lo ≤ date (a+highN j.s) i := by
    rw [dt,add_assoc]; exact start.trans le_self_add
  have rows (i : ℕ) (h : i ≤ m+1) : Nineteen.cohort j.r j.h z (date (a+highN j.s) i) :=
    (b.strip.rows _ ⟨from' i,(date_le.mpr h).trans_eq e⟩).cohort
  have ripe : lo+2818*j.s.high ≤ date (a+highN j.s) (2817*highN j.s) := by
    rw [dt]
    push_cast
    rw [high_cast]
    calc lo+2818*j.s.high = lo+j.s.high+2817*j.s.high := by ring
      _ ≤ _ := by gcongr
  have H1 : 0 < j.s.high := by rw [← high_cast]; exact_mod_cast H0
  have mat : lo+2817*j.s.high < date (a+highN j.s) (2817*highN j.s) := lt_of_lt_of_le (by
    rw [show lo+2818*j.s.high = lo+2817*j.s.high+j.s.high by ring]
    exact lt_add_of_pos_right _ H1) ripe
  have thaw : Thaw j z (a+highN j.s) (43*highN j.s) (m+1) (m+1+T) := band_thaw dry safe
    (fun t ht => (b.strip.rows t ⟨ht.1,ht.2.trans ((date_le.mpr (by omega)).trans_eq e)⟩).cohort)
    (mat.trans_le (date_le.mpr (by omega)))
  have pre : ∀ i, 43*highN j.s ≤ i → i ≤ m+1 → whole j z (a+highN j.s) i := fun i _ h => whole_of_cohort (rows i h)
  have top : ∀ k : ℕ, k < j.s.Q → stopAt j.s < rowAge j z (a+highN j.s) k (m+1) := fun k kQ => by
    have h := Stretch.top b ((from' (m+1)).trans_eq e) kQ
    rw [← e] at h
    exact h
  rcases C.retired_long wide (by omega) base le_rfl (by omega) pre thaw (fun W => brisk_late W sites (by omega) big top
    (fun stuck i mi iN k k0 kQ => by
      have wh := W.whole_marked (n := i) le_rfl (by omega) pre mi iN
        (fun i' x y => (stuck i' x (by omega) _ (by unfold center; have := two_le j; omega) (by unfold center; have := two_le j; omega)).1)
        (fun k k0 kQ => by have := W.fresh_top (by omega) (by omega) base k0 kQ; omega)
        fun i' x y k c => (stuck i' x (by omega) k (claim_span c).1 (claim_span c).2).2
      obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le k0
      have ih : date (a+highN j.s) i ≤ date (a+highN j.s) (m+1+T) := date_le.mpr iN
      have all (t : Time) (ht : t ∈ Set.Icc lo (date (a+highN j.s) i)) : Nineteen.cohort j.r j.h z t := by
        rcases le_total t (date (a+highN j.s) (43*highN j.s)) with l|l
        · exact (b.strip.rows t ⟨ht.1,l.trans ((date_le.mpr (by omega)).trans_eq e)⟩).cohort
        · obtain ⟨i',wi,ie,_,s⟩ := grid_of (j := j) l ht.2
          exact cohort_congr s (wh i' wi ie).cohort
      have late : lo+2817*j.s.high < date (a+highN j.s) i := mat.trans_le (date_le.mpr (by omega))
      exact j.thawed_rim (fun x r v l h => dry x r v l (h.trans ih)) (fun k kQ w hw => safe k kQ w ⟨hw.1,hw.2.trans ih⟩) all late le_rfl
        (j.rim_self (k := n) (by omega)) (j.cohort_resident (all _ ⟨from' i,le_rfl⟩) (by omega))) long) with br|⟨h,hN,on⟩
  · exact .inl br
  · refine .inr ⟨h,?_,hN,on⟩
    by_contra q
    obtain ⟨k,k0,kQ,am,_⟩ := on
    have up : date a h ≤ hi := by
      rw [← e,SteadyBirth.date_shift]
      exact date_le.mpr (by omega)
    have w : whole j z a h := whole_of_cohort (b.strip.rows _ ⟨start.trans (date_le.mpr (Nat.zero_le _)),up⟩).cohort
    exact am.1.2 (w.claims k0 kQ).1

end
end Gacs.Paper.SteadyBirth
