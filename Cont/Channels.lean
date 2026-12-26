module

public import Cont.Calmspan
public import Cont.Flavor

/-! **No old channel cell stands beyond the end of a row.** A channel cell is born young, and its age passes the gap only before the strip
is clean. The arms above the gap die beside a calm row. So late in a clean strip every arm cell above the gap is a growth cell. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z x o : ℤ} {a N n m n₁ : ℕ} {lo : Time} {D : Bool}

/-- **A new channel cell is young.** -/
theorem channel_born (S : Ext.Site j x a N) (nN : n+1 ≤ N) (old : ¬Ext.wing j x D (date a n))
    (new : (j.data x (date a (n+1))).kind = .channel D) : Ext.ageOf j x (date a (n+1)) ≤ j.s.compute := by
  have wg : Ext.wing j x D (date a (n+1)) := .inl new
  have on := Ext.wing_arm wg
  have ch : j.A.h x (date a (n+1)) ≠ j.A.h x (date a n) := fun e => old (by
    have e' : j.data x (date a (n+1)) = j.data x (date a n) := congrArg (fun z => (j.cell z).2) e
    unfold Ext.wing; rw [←e']; exact wg)
  obtain ⟨u,q,same⟩ := S.follows nN ch on.1
  have call := j.physical (atTime j.A.h u) x _ q.called
  have dark : ¬(atCell j.A ⟨x,u⟩).kind.live := by
    intro l
    have k := (arm_motion call l on.1 on.2).2.1
    refine old ?_
    have e' : j.data x u = j.data x (date a n) := congrArg (fun z => (j.cell z).2) same
    unfold Ext.wing
    rw [←e']
    exact k.symm ▸ wg
  exact Ext.channel_giver call ((j.table S.fund).latent q.called dark on.1) new

/-- **Channel cells stay below the gap.** -/
theorem channels_low (sites : ∀ k : ℕ, k ≤ j.s.Q+1 → Ext.Site j (Ext.spot j o D (k:ℤ)) a N) (late : j.s.Q*(266*highN j.s) ≤ n₁)
    (start : ∀ m, Ext.onAt j o D a m n₁ → Ext.ageAt j o D a m n₁ ≤ growAt j.s-j.s.Q) (nn : n₁ ≤ n) (nN : n ≤ N) :
    ∀ m, Ext.onAt j o D a m n → (j.data (Ext.spot j o D (m:ℤ)) (date a n)).kind = .channel D →
      Ext.ageAt j o D a m n ≤ growAt j.s-j.s.Q := by
  have F := (sites 0 (Nat.zero_le _)).fund
  have r := Ext.room F
  have g := grow_place F
  have q := (stages j.s).1
  induction n, nn using Nat.le_induction with
  | base => exact fun m on _ => start m on
  | succ n nn ih =>
    intro m on ch
    have rm := Ext.wing_far on.1
    have rm' := on.2
    have S := sites m (by omega)
    by_cases old : Ext.wing j (Ext.spot j o D (m:ℤ)) D (date a n)
    · have both : ∀ i, n ≤ i → i ≤ n+1 → arm j (Ext.spot j o D (m:ℤ)) (date a i) := fun i x y => by
        rcases (by omega : i = n ∨ i = n+1) with rfl|rfl
        · exact Ext.wing_arm old
        · exact Ext.wing_arm on.1
      have ad := (S.keeps (m := n) (n := n+1) (by omega) nN fun i x y => both i x y).1
      have on0 : Ext.onAt j o D a m n := ⟨old,by
        have ad' : ((j.data (Ext.spot j o D (m:ℤ)) (date a n)).repair.addr.val:ℤ) = (j.data (Ext.spot j o D (m:ℤ)) (date a (n+1))).repair.addr.val := ad
        rw [ad']; exact on.2⟩
      have S' : Site j (Ext.spot j o D (m:ℤ)) a N := ⟨S.fund,S.warm,S.tests⟩
      have kd := S'.kind_keep (m := n) (n := n+1) (by omega) nN both
      have ch0 : (j.data (Ext.spot j o D (m:ℤ)) (date a n)).kind = .channel D := Eq.trans kd ch
      have a0 := ih (by omega) m on0 ch0
      have a1 := Ext.gap_empty sites (by omega) (by omega) on0
      have a2 := S.single nN (Ext.wing_arm old) (Ext.wing_arm on.1)
      unfold Ext.ageAt at *
      omega
    · have := channel_born S nN old ch
      unfold Ext.ageAt
      omega

/-- The time after which no old channel cell stands. -/
def bareN (j : Stage p d) : ℕ := calmN j+2*spanN j

/-- **At some date no arm cell beyond the row z is above the gap**, nor over the last upper dwell. -/
theorem Clean.low_date (C : Clean j z a N) (A : armSites j z a N) (dry : j.rimClear z lo (date a N)) (l : lo+j.s.high < date a 0)
    (K : 4096 ≤ j.s.plan.K) (wide : 160000000000000000 ≤ j.s.Q) (late : bareN j ≤ N) (D : Bool) :
    ∃ n₁, j.s.Q*(266*highN j.s)+highN j.s ≤ n₁ ∧ n₁ ≤ bareN j ∧ ∀ i, n₁ ≤ i+highN j.s → i ≤ n₁ →
      ∀ m, Ext.onAt j (endOf j z D) D a m i → Ext.ageAt j (endOf j z D) D a m i ≤ growAt j.s-j.s.Q := by
  have F := C.fund
  have r := Ext.room F
  have g := grow_place F
  have q := (stages j.s).1
  have hq := Nat.mul_le_mul_right (highN j.s) wide
  have bN : bareN j = calmN j+2*spanN j := rfl
  obtain ⟨s,s1,s2,calm⟩ := C.calms A dry l K wide (by omega)
  have sN : s+spanN j ≤ N := by omega
  obtain ⟨E,hE⟩ : ∃ E, E = j.s.Q*(266*highN j.s) := ⟨_,rfl⟩
  have eE : E = 266*(j.s.Q*highN j.s) := by rw [hE]; ring
  have sp : spanN j = 1800000000000*(j.s.Q*highN j.s) := rfl
  obtain ⟨b,hb⟩ : ∃ b, b = s+E := ⟨_,rfl⟩
  have sites := fun k kQ => A D k kQ
  have sites' : ∀ k : ℕ, k ≤ j.s.Q+1 → Ext.Site j (Ext.spot j (endOf j z D) D (k:ℤ)) (a+b) (spanN j-E) := fun k kQ =>
    site_trunc ((A.shift (r := b) (by omega)) D k kQ) (by omega)
  have sh (i : ℕ) : date (a+b) i = date a (b+i) := SteadyBirth.date_shift ..
  have on_sh (m i : ℕ) : Ext.onAt j (endOf j z D) D (a+b) m i ↔ Ext.onAt j (endOf j z D) D a m (b+i) := by unfold Ext.onAt; rw [sh]
  have age_sh (m i : ℕ) : Ext.ageAt j (endOf j z D) D (a+b) m i = Ext.ageAt j (endOf j z D) D a m (b+i) := by unfold Ext.ageAt; rw [sh]
  refine ⟨s+spanN j,by omega,by omega,?_⟩
  · intro e e1 e2 m on
    by_contra! up
    have rm := Ext.wing_far on.1
    have rm' := on.2
    refine Ext.extinct_end sites' (g := growAt j.s-j.s.Q) (m := m) (n := e-b)
      (fun m i iN h => ?_) (fun i iN h => ?_) (by omega) (by omega) (by omega) ?_ (by omega) ⟨?_,?_⟩
    · rw [age_sh]
      exact Ext.gap_empty sites (by omega) (by omega) ((on_sh m i).mp h)
    · have c : claim j z (if D then (j.s.Q:ℤ)-1 else 0) (date a (b+i)) := by
        unfold Ext.rootAt at h
        rw [sh] at h
        have e : Ext.spot j (endOf j z D) D ((0:ℕ):ℤ) = pt j z (if D then (j.s.Q:ℤ)-1 else 0) := by
          unfold Ext.spot endOf pt; push_cast; ring
        rw [e] at h
        exact ⟨h.1,h.2.trans (by unfold endAddr; cases D <;> rfl)⟩
      have := calm (b+i) (by omega) (by omega) _ c
      rw [age_sh]
      have e : Ext.ageAt j (endOf j z D) D a 0 (b+i) = rowAge j z a (if D then (j.s.Q:ℤ)-1 else 0) (b+i) := by
        unfold Ext.ageAt Ext.ageOf rowAge
        have e : Ext.spot j (endOf j z D) D ((0:ℕ):ℤ) = pt j z (if D then (j.s.Q:ℤ)-1 else 0) := by
          unfold Ext.spot endOf pt; push_cast; ring
        rw [e]; rfl
      rw [e]
      exact this.imp (fun h => by omega) id
    · have d : due j.s.Q (j.s.U-1-(growAt j.s-j.s.Q+1)) j.s.Q ≤ 1742400000900*j.s.Q := by
        unfold due
        have := min_le_right (j.s.U-1-(growAt j.s-j.s.Q+1)+j.s.Q-1) j.s.Q
        omega
      have := Nat.mul_le_mul_right (highN j.s) d
      rw [Nat.mul_assoc] at this
      omega
    · exact (on_sh _ _).mpr (by rwa [show b+(e-b) = e by omega])
    · rw [age_sh,show b+(e-b) = e by omega]; exact up

/-- **Late in a clean strip the old arm cells beyond the row z are growth cells.** -/
theorem Clean.channels (C : Clean j z a N) (A : armSites j z a N) (dry : j.rimClear z lo (date a N)) (l : lo+j.s.high < date a 0)
    (K : 4096 ≤ j.s.plan.K) (wide : 160000000000000000 ≤ j.s.Q) (late : bareN j ≤ n) (nN : n ≤ N)
    (on : Ext.onAt j (endOf j z D) D a m n) (high : growAt j.s-j.s.Q < Ext.ageAt j (endOf j z D) D a m n) :
    (j.data (Ext.spot j (endOf j z D) D (m:ℤ)) (date a n)).kind = .growth D := by
  have q := (stages j.s).1
  obtain ⟨n₁,l1,l2,low⟩ := C.low_date A dry l K wide (late.trans nN) D
  have sites := fun k kQ => A D k kQ
  rcases on.1 with ch|gr
  · exact absurd (channels_low sites (n₁ := n₁) (by omega) (low n₁ (by omega) le_rfl) (by omega) nN m on ch) (by omega)
  · exact gr

end
end Gacs.Paper.SteadyBirth
