module

public import Cont.Tired
public import Cont.Channels
public import Cont.Endroot

/-! **An old arm stands for less than `lateN` dates.** -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m e : ℕ} {D : Bool} {lo : Time}

/-- The longest time for which an old arm stands. -/
def lateN (j : Stage p d) : ℕ := 102010000000*(j.s.Q*highN j.s)

/-- While the row is at rest, an old arm comes to its end. -/
theorem rest_ends (F : funded j.s) (A : armSites j z a N) (wide : 160000000000000000 ≤ j.s.Q) (eN : e+freeN j ≤ N)
    (rest : ∀ n, e ≤ n → n ≤ e+freeN j → restful j z a n)
    (arm : ∀ m n, n ≤ N → Ext.aboveAt j (endOf j z D) D (growAt j.s-j.s.Q) a m n → j.s.U ≤ Ext.ageAt j (endOf j z D) D a m n+13000*j.s.Q)
    (on : Ext.aboveAt j (endOf j z D) D (growAt j.s-j.s.Q) a m (e+freeN j)) : False := by
  have H := highN_pos j
  have two := two_le j
  have big := big_age F
  have gp := grow_place F
  have one := Nat.mul_le_mul_right (highN j.s) wide
  have fs : freeN j = 2000000*(j.s.Q*highN j.s) := rfl
  have late := arm m _ eN on
  have on := on.1
  have sites' : ∀ k : ℕ, k ≤ j.s.Q+1 → Ext.Site j (Ext.spot j (endOf j z D) D (k:ℤ)) (a+e) (freeN j) := fun k kQ =>
    site_trunc ((A.shift (r := e) (by omega)) D k kQ) (by omega)
  have sh (i : ℕ) : date (a+e) i = date a (e+i) := SteadyBirth.date_shift ..
  have on_sh (m i : ℕ) : Ext.onAt j (endOf j z D) D (a+e) m i ↔ Ext.onAt j (endOf j z D) D a m (e+i) := by unfold Ext.onAt; rw [sh]
  have age_sh (m i : ℕ) : Ext.ageAt j (endOf j z D) D (a+e) m i = Ext.ageAt j (endOf j z D) D a m (e+i) := by unfold Ext.ageAt; rw [sh]
  have rm := Ext.wing_far on.1
  have rm' := on.2
  refine Ext.extinct_end sites' (g := j.s.U-13000*j.s.Q-1) (m := m) (n := freeN j)
    (fun m i iN h => ?_) (fun i iN h => ?_) (by omega) (by omega) (by omega) ?_ le_rfl ⟨?_,?_⟩
  · rw [age_sh]
    intro eq
    have := arm m (e+i) (by omega) ⟨(on_sh m i).mp h,by omega⟩
    omega
  · have c : claim j z (if D then (j.s.Q:ℤ)-1 else 0) (date a (e+i)) := by
      unfold Ext.rootAt at h
      rw [sh] at h
      have e : Ext.spot j (endOf j z D) D ((0:ℕ):ℤ) = pt j z (if D then (j.s.Q:ℤ)-1 else 0) := by
        unfold Ext.spot endOf pt; push_cast; ring
      rw [e] at h
      exact ⟨h.1,h.2.trans (by unfold endAddr; cases D <;> rfl)⟩
    have := rest (e+i) (by omega) (by omega) _ c
    rw [age_sh]
    have e : Ext.ageAt j (endOf j z D) D a 0 (e+i) = rowAge j z a (if D then (j.s.Q:ℤ)-1 else 0) (e+i) := by
      unfold Ext.ageAt Ext.ageOf rowAge
      have e : Ext.spot j (endOf j z D) D ((0:ℕ):ℤ) = pt j z (if D then (j.s.Q:ℤ)-1 else 0) := by
        unfold Ext.spot endOf pt; push_cast; ring
      rw [e]; rfl
    rw [e]
    exact this.imp (fun h => by omega) id
  · have d : due j.s.Q (j.s.U-1-(j.s.U-13000*j.s.Q-1+1)) j.s.Q ≤ 1717000*j.s.Q := by
      unfold due
      have := min_le_right (j.s.U-1-(j.s.U-13000*j.s.Q-1+1)+j.s.Q-1) j.s.Q
      omega
    have := Nat.mul_le_mul_right (highN j.s) d
    rw [Nat.mul_assoc] at this
    omega
  · exact (on_sh _ _).mpr on
  · rw [age_sh]; omega

/-- **An old arm does not stand for `lateN` dates**, whatever the row beside it does. -/
theorem Clean.late_short (C : Clean j z a N) (A : armSites j z a N) (dry : j.rimClear z lo (date a N)) (l : lo+j.s.high < date a 0)
    (K : 4096 ≤ j.s.plan.K) (wide : 160000000000000000 ≤ j.s.Q) (long : lateN j ≤ N)
    (arm : ∀ m n, n ≤ N → Ext.aboveAt j (endOf j z D) D (growAt j.s-j.s.Q) a m n → j.s.U ≤ Ext.ageAt j (endOf j z D) D a m n+13000*j.s.Q)
    (here : ∀ n, n ≤ N → ∃ m, Ext.aboveAt j (endOf j z D) D (growAt j.s-j.s.Q) a m n) : False := by
  have H := highN_pos j
  have two := two_le j
  have one := Nat.mul_le_mul_right (highN j.s) wide
  have fs : freeN j = 2000000*(j.s.Q*highN j.s) := rfl
  have ls : lateN j = 102010000000*(j.s.Q*highN j.s) := rfl
  have eb : burst j = 533*(j.s.Q*highN j.s)+267*highN j.s := rfl
  have er : reachN j = 1300000000000*(j.s.Q*highN j.s) := rfl
  -- a dry stretch of 102000000000·X dates
  have dryly : ∀ r, r+102000000000*(j.s.Q*highN j.s) ≤ N → (∀ h, r ≤ h → h ≤ r+102000000000*(j.s.Q*highN j.s) → ¬hot j z a h) → False := by
    intro r rN no
    obtain ⟨M,hM⟩ : ∃ M, M = 102000000000*(j.s.Q*highN j.s) := ⟨_,rfl⟩
    rw [← hM] at rN no
    have sh (i : ℕ) : date (a+r) i = date a (r+i) := SteadyBirth.date_shift ..
    have A' : armSites j z (a+r) M := fun b k kQ => site_trunc ((A.shift (r := r) (by omega)) b k kQ) (by omega)
    have ab (m i : ℕ) : Ext.aboveAt j (endOf j z D) D (growAt j.s-j.s.Q) (a+r) m i ↔
        Ext.aboveAt j (endOf j z D) D (growAt j.s-j.s.Q) a m (r+i) := by unfold Ext.aboveAt Ext.onAt Ext.ageAt; rw [sh]
    have ag (m i : ℕ) : Ext.ageAt j (endOf j z D) D (a+r) m i = Ext.ageAt j (endOf j z D) D a m (r+i) := by unfold Ext.ageAt; rw [sh]
    have arm' : ∀ m n, n ≤ M → Ext.aboveAt j (endOf j z D) D (growAt j.s-j.s.Q) (a+r) m n →
        j.s.U ≤ Ext.ageAt j (endOf j z D) D (a+r) m n+13000*j.s.Q := fun m n nM h => by
      rw [ag]; exact arm m _ (by omega) ((ab m n).mp h)
    obtain ⟨e,_,eM,rest⟩ := (C.part (m := r) (n := M) rN).tired_dry A' (lo := lo)
      (fun x s v h q => dry x s v h (q.trans (by rw [sh]; exact date_le.mpr rN)))
      (l.trans_le (by rw [sh]; exact date_le.mpr (by omega))) K wide
      (fun h hM on => no (r+h) (by omega) (by omega) (hot_shift.mp on)) (by omega) arm'
    obtain ⟨m,hm⟩ := here (r+(e+freeN j)) (by omega)
    exact rest_ends C.fund A' wide eM rest arm' ((ab m _).mpr hm)
  by_cases ex : ∃ h, h ≤ 102000000000*(j.s.Q*highN j.s) ∧ hot j z a h
  swap
  · push Not at ex
    exact dryly 0 (by omega) fun h _ y => ex h (by omega)
  obtain ⟨h,hN,on⟩ := ex
  have S : Clean j z a (lateN j) := by
    have := C.part (m := 0) (n := lateN j) (by omega)
    rwa [Nat.add_zero] at this
  by_cases far : burst j+freeN j ≤ h
  · -- bare long before the hot date
    obtain ⟨m,hm⟩ := here (0+freeN j) (by omega)
    exact rest_ends (e := 0) C.fund A wide (by omega) (fun n _ y k c =>
      (S.rowsites.before (by omega) (by omega) on (m := n) (by omega) k c).elim) arm hm
  · -- no hot date later
    refine dryly (h+burst j+1) (by omega) fun h' x y on' => ?_
    have := S.rowsites.cluster (by omega) (m := h') (n := h) (by omega) on on'
    omega

end
end Gacs.Paper.SteadyBirth
