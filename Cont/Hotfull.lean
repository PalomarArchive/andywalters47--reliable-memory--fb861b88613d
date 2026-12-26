module

public import Cont.Unspent
public import Cont.Erode

/-! **The full arm before a hot date.** On a clean strip, late enough, one growth cell of the line of the target at the last age shows
a full arm for the 467 Q H dates before. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {o z k : ℤ} {a N n h : ℕ} {D : Bool} {lo : Time}

theorem fresh_shift {r : ℕ} (f : fresh j z (a+r) n) : fresh j z a (r+n) :=
  ⟨whole_shift.mp f.row,fun k k0 kQ => by have := f.young k k0 kQ; rwa [date_shift] at this,by have := f.low; rwa [date_shift] at this⟩

/-- An arm whose address belongs to pitch k is aimed at k. -/
theorem aim_of {t : Time} (on : arm j (pt j z k) t) (ad : rawAt j (pt j z k) t = k+sign D*j.s.Q) (k0 : 0 ≤ k) (kQ : k < j.s.Q) : aimed j z k t := by
  refine ⟨on,?_⟩
  rw [ad]
  cases D
  · rw [show k+sign false*(j.s.Q:ℤ) = k+(j.s.Q:ℤ)*(-1) by simp [sign],Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt k0 kQ
  · rw [show k+sign true*(j.s.Q:ℤ) = k+(j.s.Q:ℤ)*1 by simp [sign],Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt k0 kQ

/-- **All ages of the row are near the last age**, 1000 Q H dates before a hot date. -/
theorem Rowsites.old_start {X : ℕ} (R : Rowsites j z a (1000*X)) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (on : aimed j z k (date a (1000*X)))
    (last : ageOf j (pt j z k) (date a (1000*X)) = j.s.U-1) (hX : X = j.s.Q*highN j.s) {l : ℤ} (l0 : 0 ≤ l) (lQ : l < j.s.Q) :
    j.s.U-1 ≤ ageOf j (pt j z l) (date a 0)+12000*j.s.Q := by
  have two := (stages j.s).1
  have hp := low_pos j.s
  obtain ⟨dir,r,rQ,e⟩ : ∃ dir : Bool, ∃ r : ℕ, r < j.s.Q ∧ l = k+r*Twelve.sign dir := by
    rcases le_total k l with h|h
    · exact ⟨true,(l-k).toNat,by omega,by simp only [Twelve.sign,ite_true]; omega⟩
    · exact ⟨false,(k-l).toNat,by omega,by simp only [Twelve.sign,Bool.false_eq_true,ite_false]; omega⟩
  subst e
  obtain ⟨i,x,_,w,g⟩ := R.along (by omega) le_rfl on (by omega) (by omega) k0 kQ dir r rQ l0 lQ
  have S := R _ l0 lQ
  have all := S.veteran (by omega) x w.1 g (by omega)
  obtain ⟨K,le,K1⟩ := Ext.Site.climbed (⟨S.fund,S.warm,S.tests⟩ : Ext.Site j _ a (1000*X)) (Nat.zero_le i) x fun q _ y => all q y
  have le' : ageOf j (pt j z (k+r*Twelve.sign dir)) (date a i) ≤ ageOf j (pt j z (k+r*Twelve.sign dir)) (date a 0)+K := le
  have K2 : K ≤ 2000*j.s.Q := by
    rcases K1 with rfl|⟨c,_,cn,_,far⟩
    · omega
    · by_contra big
      have rt := Nat.mul_le_mul_left j.s.Q (ratio j.s)
      have y := Nat.mul_le_mul_right (lowN j.s) (show 2000*j.s.Q ≤ K-1 by omega)
      have e1 : j.s.Q*(402*highN j.s) = 402*(j.s.Q*highN j.s) := by ring
      have e2 : j.s.Q*(403*lowN j.s) = 403*(j.s.Q*lowN j.s) := by ring
      have e3 : 2000*j.s.Q*lowN j.s = 2000*(j.s.Q*lowN j.s) := by ring
      rw [e1,e2,← hX] at rt
      rw [e3] at y
      have pos : 0 < j.s.Q*lowN j.s := Nat.mul_pos (by omega) hp
      omega
  omega

section strip
variable (P : Clean j o a N) (A : armSites j o a N) (dry : j.rimClear o lo (date a N)) (l : lo+j.s.high < date a 0)
    (K : 4096 ≤ j.s.plan.K) (wide : 160000000000000000 ≤ j.s.Q) (ez : z = pt j o (sign D*j.s.Q)) (C : Clean j z a N)
include P A dry l K wide ez C

/-- **The full arm before a hot date.** -/
theorem Clean.hot_full (late : bareN j+1000*(j.s.Q*highN j.s) ≤ h) (hN : h ≤ N) (k0 : 0 ≤ k) (kQ : k < j.s.Q)
    (on : arm j (pt j z k) (date a h)) (ng : ¬seedAt j (pt j z k) (date a h)) (ad : rawAt j (pt j z k) (date a h) = k+sign D*j.s.Q)
    (last : ageOf j (pt j z k) (date a h) = j.s.U-1) :
    fullArm j z (a+(h-1000*(j.s.Q*highN j.s))) (467*(j.s.Q*highN j.s)) D := by
  have Q1 := (stages j.s).1
  have H1 : 1 ≤ highN j.s := (low_pos j.s).trans_le (low_high j.s)
  have g2 : stopAt j.s = j.s.U-10200000000*j.s.Q := rfl
  have g := grow_place P.fund
  obtain ⟨r,hr⟩ : ∃ r, r = h-1000*(j.s.Q*highN j.s) := ⟨_,rfl⟩
  have C1 : Clean j z (a+r) (1000*(j.s.Q*highN j.s)) := C.part (by omega)
  rw [← hr]
  have e : date (a+r) (1000*(j.s.Q*highN j.s)) = date a h := by rw [date_shift]; congr 1; omega
  have aim : aimed j z k (date (a+r) (1000*(j.s.Q*highN j.s))) := by
    rw [e]
    refine ⟨on,?_⟩
    rw [ad]
    have : k+sign D*(j.s.Q:ℤ) = k+(j.s.Q:ℤ)*sign D := by ring
    rw [this,Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt k0 kQ
  intro i iQ m mM
  obtain ⟨l0,lQ⟩ := spot_in (j := j) (D := D) iQ
  obtain ⟨x,rw',sd,w,mw,wn,_,all,old⟩ := C1.rowsites.line (by omega) le_rfl aim (by rw [e]; omega) k0 kQ l0 lQ (m := m) (by omega)
  have S := C1.rowsites _ l0 lQ
  have sp := S.speed mw wn fun q _ h' => all q h'
  have t1 := tread_low (j.data (pt j z (spot j D i)) (date (a+r) w))
  have t2 := tread_high (j.data (pt j z (spot j D i)) (date (a+r) m))
  change j.s.U ≤ (j.data (pt j z (spot j D i)) (date (a+r) w)).repair.age.val+1+6*j.s.Q at old
  have age : stopAt j.s < ageOf j (pt j z (spot j D i)) (date (a+r) m) := by
    change stopAt j.s < (j.data (pt j z (spot j D i)) (date (a+r) m)).repair.age.val
    by_contra! small
    have rt := Nat.mul_le_mul_left j.s.Q (ratio j.s)
    have r1 : j.s.Q*(402*highN j.s) = 402*(j.s.Q*highN j.s) := by ring
    have r2 : j.s.Q*(403*lowN j.s) = 403*(j.s.Q*lowN j.s) := by ring
    rw [r1,r2] at rt
    have gap : tread (j.data (pt j z (spot j D i)) (date (a+r) m))+1+1003*j.s.Q ≤ tread (j.data (pt j z (spot j D i)) (date (a+r) w)) := by omega
    have mul := Nat.mul_le_mul_left (lowN j.s) gap
    have r3 : lowN j.s*(tread (j.data (pt j z (spot j D i)) (date (a+r) m))+1+1003*j.s.Q) =
        lowN j.s*(tread (j.data (pt j z (spot j D i)) (date (a+r) m))+1)+1003*(j.s.Q*lowN j.s) := by ring
    rw [r3] at mul
    have pos : 0 < j.s.Q*highN j.s := Nat.mul_pos (by omega) H1
    omega
  rw [e] at rw' sd
  rw [date_shift] at x rw' sd age ⊢
  refine P.stem_grown A dry l K wide ez (by omega) (by omega) l0 lQ x (fun s => ng (sd.mpr s)) ?_ age
  rw [rw',ad]; ring

end strip

end
end Gacs.Paper.SteadyBirth
