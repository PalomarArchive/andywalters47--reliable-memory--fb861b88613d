module

public import Cont.Primed

/-! **The cells of an arm over a target body late in a clean strip.** The row of z was filled from the row of o, one body away. From
date `bareN` on an old arm cell of z is a growth cell with the flag on and the retire bit off, and its timer is not expired: at the
date `low_date` no arm cell was above the gap, and a cell born later starts below the last ages. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {o z k : ℤ} {a N n i : ℕ} {D : Bool} {lo : Time}

/-- The number of the cell k of the target, counted from the parent row. -/
def stem (j : Stage p d) (D : Bool) (k : ℤ) : ℕ := (if D then k+1 else j.s.Q-k).toNat

theorem stem_cast (k0 : 0 ≤ k) (kQ : k < j.s.Q) : ((stem j D k : ℕ):ℤ) = if D then k+1 else j.s.Q-k := by
  unfold stem
  cases D <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem stem_spot (ez : z = pt j o (sign D*j.s.Q)) (k0 : 0 ≤ k) (kQ : k < j.s.Q) :
    Ext.spot j (endOf j o D) D ((stem j D k:ℕ):ℤ) = pt j z k := by
  rw [stem_cast k0 kQ,ez]
  unfold Ext.spot endOf pt
  cases D <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] <;> ring

theorem stem_age (ez : z = pt j o (sign D*j.s.Q)) (k0 : 0 ≤ k) (kQ : k < j.s.Q) :
    Ext.ageAt j (endOf j o D) D a (stem j D k) n = ageOf j (pt j z k) (date a n) := by
  unfold Ext.ageAt
  rw [stem_spot ez k0 kQ]
  rfl

theorem stem_on (ez : z = pt j o (sign D*j.s.Q)) (k0 : 0 ≤ k) (kQ : k < j.s.Q)
    (w : (j.data (pt j z k) (date a n)).kind.extension D) (ad : rawAt j (pt j z k) (date a n) = k+sign D*j.s.Q) :
    Ext.onAt j (endOf j o D) D a (stem j D k) n := by
  unfold Ext.onAt
  rw [stem_spot ez k0 kQ]
  refine ⟨w,?_⟩
  have ad' : ((j.data (pt j z k) (date a n)).repair.addr.val:ℤ) = k+sign D*j.s.Q := ad
  rw [ad',stem_cast k0 kQ]
  unfold away
  cases D <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] <;> ring

/-- An arm cell of the line of the target which is no germ points away from the parent. -/
theorem stem_wing (k0 : 0 ≤ k) (kQ : k < j.s.Q) (on : arm j (pt j z k) (date a n)) (ng : ¬seedAt j (pt j z k) (date a n))
    (ad : rawAt j (pt j z k) (date a n) = k+sign D*j.s.Q) : (j.data (pt j z k) (date a n)).kind.extension D := by
  have ad' : ((j.data (pt j z k) (date a n)).repair.addr.val:ℤ) = k+sign D*j.s.Q := ad
  have aw : 1 ≤ away j.s D (j.data (pt j z k) (date a n)).repair.addr.val := by
    rw [ad']
    unfold away
    cases D <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] <;> omega
  exact (Ext.kin_at on.1 ng (by omega)).1 aw

section strip
variable (P : Clean j o a N) (A : armSites j o a N) (dry : j.rimClear o lo (date a N)) (l : lo+j.s.high < date a 0)
    (K : 4096 ≤ j.s.plan.K) (wide : 160000000000000000 ≤ j.s.Q) (ez : z = pt j o (sign D*j.s.Q))
include P A dry l K wide ez

/-- **An old arm cell is a growth cell.** -/
theorem Clean.stem_grown (late : bareN j ≤ n) (nN : n ≤ N) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (on : arm j (pt j z k) (date a n))
    (ng : ¬seedAt j (pt j z k) (date a n)) (ad : rawAt j (pt j z k) (date a n) = k+sign D*j.s.Q)
    (old : stopAt j.s < ageOf j (pt j z k) (date a n)) : armAt j z D k (date a n) := by
  have O := stem_on ez k0 kQ (stem_wing k0 kQ on ng ad) ad
  have g := grow_place P.fund
  have g2 : stopAt j.s = j.s.U-10200000000*j.s.Q := rfl
  have h := P.channels A dry l K wide late nN O (by rw [stem_age ez k0 kQ]; omega)
  rw [stem_spot ez k0 kQ] at h
  exact ⟨h,ad,old⟩

/-- **An old arm cell carries no retire bit.** -/
theorem Clean.stem_plain (late : bareN j ≤ n) (nN : n ≤ N) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (x : armAt j z D k (date a n)) :
    (atCell j.A ⟨pt j z k,date a n⟩).doomed = false := by
  have g := grow_place P.fund
  have g2 : stopAt j.s = j.s.U-10200000000*j.s.Q := rfl
  have w : (j.data (pt j z k) (date a n)).kind = .growth D := x.1
  have O := stem_on ez k0 kQ (by rw [w]; exact .inr rfl) x.2.1
  have old : stopAt j.s < ageOf j (pt j z k) (date a n) := x.2.2
  have h := P.flags A dry l K wide late nN O (by rw [stem_age ez k0 kQ]; omega)
  rw [stem_spot ez k0 kQ] at h
  exact h.2

/-- **The timer of an old arm cell is not expired.** -/
theorem Clean.stem_unspent (C : Clean j z a N) (size : N ≤ 5000000000000000*(j.s.Q*lowN j.s)) (late : bareN j ≤ n) (nN : n ≤ N)
    (k0 : 0 ≤ k) (kQ : k < j.s.Q) (x : armAt j z D k (date a n)) :
    ¬(j.readControl (pt j z k) (date a n)).center.2.expired := by
  have U1 := (period_size P.fund K).1
  have g := grow_place P.fund
  have g2 : stopAt j.s = j.s.U-10200000000*j.s.Q := rfl
  have Q1 := (stages j.s).1
  have S := C.rowsites k k0 kQ
  obtain ⟨n₁,_,n1,low⟩ := P.low_date A dry l K wide (late.trans nN) D
  obtain ⟨f,fn,all,st⟩ := run_start (P := fun i => arm j (pt j z k) (date a i)) x.arm
  obtain ⟨m,hm⟩ : ∃ m, m = max f n₁ := ⟨_,rfl⟩
  have mn : m ≤ n := by omega
  have all' : ∀ i, m ≤ i → i ≤ n → arm j (pt j z k) (date a i) := fun i h h' => all i (by omega) h'
  have ages : ageOf j (pt j z k) (date a m) ≤ stopAt j.s := by
    rcases le_or_gt f n₁ with h|h
    · obtain rfl : m = n₁ := by omega
      have kd := S.kind_keep mn nN all'
      have ad := (S.keeps mn nN all').1
      have w : (j.data (pt j z k) (date a m)).kind = .growth D := kd.trans x.1
      have O := stem_on ez k0 kQ (by rw [w]; exact .inr rfl) (ad.trans x.2.1)
      have := low m (by omega) le_rfl _ O
      rw [stem_age ez k0 kQ] at this
      omega
    · obtain rfl : m = f := by omega
      obtain ⟨r,rfl⟩ : ∃ r, m = r+1 := ⟨m-1,by omega⟩
      exact S.young (by omega) (st.resolve_left (by omega)) (all' _ le_rfl mn)
  refine C.watched.reset_unexpired (T := 5000000000000000*j.s.Q) S k0 kQ mn nN (fun q h h' => (all' q h h').1) (fun lt => ?_) ?_ (by omega)
  · have : j.s.U-1 ≤ ageOf j (pt j z k) (date a m)+12000*j.s.Q := lt.2.2.2.2
    omega
  · rw [Nat.mul_assoc]; omega

end strip
end
end Gacs.Paper.SteadyBirth
