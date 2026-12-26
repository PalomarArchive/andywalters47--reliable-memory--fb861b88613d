module

public import Cont.Hotfull

/-! **The long full arm before a hot date**, followed back to the date at which its last cell was born, or to `low_date`. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

section start
variable {p : Design} {d : ℝ} {j : Stage p d} {o z : ℤ} {a N h : ℕ} {D : Bool} {lo : Time}

/-- **The start of a full arm.** All pitches of z hold arm cells from date s on, and at date s one of them is not old. -/
theorem Clean.arm_start (P : Clean j o a N) (A : armSites j o a N) (dry : j.rimClear o lo (date a N)) (l : lo+j.s.high < date a 0)
    (K : 4096 ≤ j.s.plan.K) (wide : 160000000000000000 ≤ j.s.Q) (ez : z = pt j o (sign D*j.s.Q)) (C : Clean j z a N)
    (late : bareN j ≤ h) (hN : h ≤ N) (F : ∀ k : ℤ, 0 ≤ k → k < j.s.Q → armAt j z D k (date a h)) :
    ∃ s, s ≤ h ∧ (∀ i, s ≤ i → i ≤ h → ∀ k : ℤ, 0 ≤ k → k < j.s.Q → arm j (pt j z k) (date a i)) ∧
      ∃ k : ℤ, 0 ≤ k ∧ k < j.s.Q ∧ ageOf j (pt j z k) (date a s) ≤ stopAt j.s := by
  have Q1 := (stages j.s).1
  have g := grow_place P.fund
  have g2 : stopAt j.s = j.s.U-10200000000*j.s.Q := rfl
  obtain ⟨n₁,_,n1,low⟩ := P.low_date A dry l K wide (late.trans hN) D
  obtain ⟨f,fn,all,st⟩ := run_start (P := fun i => ∀ k : ℤ, 0 ≤ k → k < j.s.Q → arm j (pt j z k) (date a i))
    (n := h) fun k k0 kQ => (F k k0 kQ).arm
  rcases le_or_gt f n₁ with c|c
  · refine ⟨n₁,by omega,fun i i1 i2 => all i (by omega) i2,0,le_rfl,by omega,?_⟩
    have S := C.rowsites 0 le_rfl (by omega)
    have run : ∀ i, n₁ ≤ i → i ≤ h → arm j (pt j z 0) (date a i) := fun i i1 i2 => all i (by omega) i2 0 le_rfl (by omega)
    have kd := S.kind_keep (by omega) hN run
    have ad := (S.keeps (by omega) hN run).1
    have x := F 0 le_rfl (by omega)
    have w : (j.data (pt j z 0) (date a n₁)).kind = .growth D := kd.trans x.1
    have O := stem_on ez le_rfl (by omega) (by rw [w]; exact .inr rfl) (ad.trans x.2.1)
    have := low n₁ (by omega) le_rfl _ O
    rw [stem_age ez le_rfl (by omega)] at this
    omega
  · obtain ⟨r,rfl⟩ : ∃ r, f = r+1 := ⟨f-1,by omega⟩
    have off := st.resolve_left (by omega)
    push Not at off
    obtain ⟨k,k0,kQ,off⟩ := off
    exact ⟨r+1,fn,all,k,k0,kQ,(C.rowsites k k0 kQ).young (by omega) off (all _ le_rfl fn k k0 kQ)⟩

/-- **The long full arm before a hot date.** All pitches of z hold aimed arm cells for 1.3 * 10^12 Q H, up to 533 Q H before h. -/
theorem Clean.hot_run (P : Clean j o a N) (A : armSites j o a N) (dry : j.rimClear o lo (date a N)) (l : lo+j.s.high < date a 0)
    (K : 4096 ≤ j.s.plan.K) (wide : 160000000000000000 ≤ j.s.Q) (ez : z = pt j o (sign D*j.s.Q)) (C : Clean j z a N)
    (late : bareN j+1000*(j.s.Q*highN j.s) ≤ h) (hN : h ≤ N) {k : ℤ} (k0 : 0 ≤ k) (kQ : k < j.s.Q)
    (on : arm j (pt j z k) (date a h)) (ng : ¬seedAt j (pt j z k) (date a h)) (ad : rawAt j (pt j z k) (date a h) = k+sign D*j.s.Q)
    (last : ageOf j (pt j z k) (date a h) = j.s.U-1) :
    ∃ s, s+1300000000000*(j.s.Q*highN j.s) ≤ h ∧ (∀ i, s ≤ i → i+533*(j.s.Q*highN j.s) ≤ h → ∀ k : ℤ, 0 ≤ k → k < j.s.Q → aimed j z k (date a i)) ∧
      ∃ k : ℤ, 0 ≤ k ∧ k < j.s.Q ∧ ageOf j (pt j z k) (date a s) ≤ stopAt j.s := by
  have Q1 := (stages j.s).1
  have F := P.hot_full A dry l K wide ez C late hN k0 kQ on ng ad last
  have big := Nat.mul_le_mul_right (highN j.s) wide
  have H1 := highN_pos j
  obtain ⟨X,hX⟩ : ∃ X, X = j.s.Q*highN j.s := ⟨_,rfl⟩
  rw [← hX] at late F big ⊢
  obtain ⟨r,hr⟩ : ∃ r, r = h-1000*X := ⟨_,rfl⟩
  rw [← hr] at F
  have early : ∀ l : ℤ, 0 ≤ l → l < j.s.Q → ∀ m, h ≤ m+1000*X → m+533*X ≤ h → armAt j z D l (date a m) := fun l l0 lQ m m1 m2 => by
    obtain ⟨i',iQ',e'⟩ := spot_onto (j := j) l0 lQ D
    have x := F i' iQ' (m-r) (by omega)
    rwa [e',date_shift,show r+(m-r) = m by omega] at x
  have mod (l : ℤ) (l0 : 0 ≤ l) (lQ : l < j.s.Q) : (l+sign D*(j.s.Q:ℤ))%(j.s.Q:ℤ) = l := by
    have : l+sign D*(j.s.Q:ℤ) = l+(j.s.Q:ℤ)*sign D := by ring
    rw [this,Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt l0 lQ
  obtain ⟨s,sh,all,k₁,k10,k1Q,low₁⟩ := P.arm_start A dry l K wide ez C (h := r) (by omega) (by omega)
    fun k k0 kQ => early k k0 kQ _ (by omega) (by omega)
  refine ⟨s,?_,fun i i1 i2 k k0 kQ => ?_,k₁,k10,k1Q,low₁⟩
  · by_contra! near
    have C2 : Clean j z (a+r) (1000*X) := C.part (by omega)
    have e : date (a+r) (1000*X) = date a h := by rw [date_shift]; congr 1; omega
    have aim : aimed j z k (date (a+r) (1000*X)) := by
      rw [e]
      refine ⟨on,?_⟩
      rw [ad]
      exact mod k k0 kQ
    obtain ⟨_,_,_,w,mw,wn,_,al',old⟩ := C2.rowsites.line (by omega) le_rfl aim (by rw [e]; omega) k0 kQ k10 k1Q (m := 467*X) (by omega)
    rw [date_shift] at old
    have S := C.rowsites k₁ k10 k1Q
    have sp := S.speed (m := s) (n := r+w) (by omega) (by omega) fun i i1 i2 => by
      rcases le_total i r with c|c
      · exact all i i1 (by omega) k₁ k10 k1Q
      · have x := al' (i-r) (by omega)
        rwa [date_shift,show r+(i-r) = i by omega] at x
    have t1 := tread_low (j.data (pt j z k₁) (date a (r+w)))
    have t2 := tread_high (j.data (pt j z k₁) (date a s))
    change j.s.U ≤ (j.data (pt j z k₁) (date a (r+w))).repair.age.val+1+6*j.s.Q at old
    change (j.data (pt j z k₁) (date a s)).repair.age.val ≤ stopAt j.s at low₁
    have g := grow_place P.fund
    have g2 : stopAt j.s = j.s.U-10200000000*j.s.Q := rfl
    have rt := Nat.mul_le_mul_left j.s.Q (ratio j.s)
    have r1 : j.s.Q*(402*highN j.s) = 402*X := by rw [hX]; ring
    have r2 : j.s.Q*(403*lowN j.s) = 403*(j.s.Q*lowN j.s) := by ring
    rw [r1,r2] at rt
    have gap : tread (j.data (pt j z k₁) (date a s))+1+1330000000000*j.s.Q ≤ tread (j.data (pt j z k₁) (date a (r+w))) := by omega
    have mul := Nat.mul_le_mul_left (lowN j.s) gap
    have r3 : lowN j.s*(tread (j.data (pt j z k₁) (date a s))+1+1330000000000*j.s.Q) =
        lowN j.s*(tread (j.data (pt j z k₁) (date a s))+1)+1330000000000*(j.s.Q*lowN j.s) := by ring
    rw [r3] at mul
    omega
  · rcases le_total i r with e|e
    · refine ⟨all i i1 e k k0 kQ,?_⟩
      rw [((C.rowsites k k0 kQ).keeps e (by omega) fun q q1 q2 => all q (by omega) q2 k k0 kQ).1,
        show rawAt j (pt j z k) (date a r) = _ from (early k k0 kQ r (by omega) (by omega)).2.1]
      exact mod k k0 kQ
    · have x := early k k0 kQ i (by omega) i2
      exact ⟨x.arm,by rw [show rawAt j (pt j z k) (date a i) = _ from x.2.1]; exact mod k k0 kQ⟩

end start
end
end Gacs.Paper.SteadyBirth
