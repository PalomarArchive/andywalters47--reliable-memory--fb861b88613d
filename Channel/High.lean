module

public import Channel.Stay
public import Cont.Armless

/-! **Growth arms and the clock of their row.** From a date without arm cells on, every growth cell of an arm has an age above `growAt`.
Hence no growth cell stands beyond the row while its end cell is in the first ages of the next period. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z x o : ℤ} {a N n m n₀ n₁ : ℕ} {lo : Time} {D : Bool}

/-- **A growth cell born in the strip is old.** -/
theorem growth_high (S : Ext.Site j x a N) (_ : highN j.s ≤ n₀) (none : ¬Ext.wing j x D (date a n₀)) (nn : n₀ ≤ n) (nN : n ≤ N)
    (gr : (j.data x (date a n)).kind = .growth D) : growAt j.s < Ext.ageOf j x (date a n) := by
  induction n, nn using Nat.le_induction with
  | base => exact absurd (.inr gr) none
  | succ n nn ih =>
    have on : Ext.wing j x D (date a (n+1)) := .inr gr
    by_cases old : Ext.wing j x D (date a n)
    · have both : ∀ i, n ≤ i → i ≤ n+1 → arm j x (date a i) := fun i x y => by
        rcases (by omega : i = n ∨ i = n+1) with rfl|rfl
        · exact Ext.wing_arm old
        · exact Ext.wing_arm on
      have S' : Site j x a N := ⟨S.fund,S.warm,S.tests⟩
      have kd := S'.kind_keep (m := n) (n := n+1) (by omega) nN both
      exact (ih (by omega) (Eq.trans kd gr)).trans_le (S.keeps (m := n) (n := n+1) (by omega) nN both).2
    · obtain ⟨u,_,gv⟩ := S.source nN old on
      have h := (gv.grow gr).2
      rw [gv.age] at h
      exact h

/-- **No growth cell beyond a row in the first part of its period.** At the date n₀ the row has no arm; from the date r on its end cell is
not in the growth ages. -/
theorem Clean.no_growth (C : Clean j z a N) (A : armSites j z a N) (dry : j.rimClear z lo (date a N)) (l : lo+j.s.high < date a 0)
    (K : 4096 ≤ j.s.plan.K) (wide : 160000000000000000 ≤ j.s.Q) {r : ℕ} (n₀r : n₀ ≤ r) (early : highN j.s ≤ n₀)
    (none : ∀ m, ¬Ext.onAt j (endOf j z D) D a m n₀) (late : r+bareN j ≤ n) (nN : n ≤ N)
    (root : ∀ i, r ≤ i → i ≤ n → Ext.rootAt j (endOf j z D) D a i → Ext.ageAt j (endOf j z D) D a 0 i ≤ growAt j.s)
    (on : Ext.onAt j (endOf j z D) D a m n) : (j.data (Ext.spot j (endOf j z D) D (m:ℤ)) (date a n)).kind ≠ .growth D := by
  intro gr
  have q := (stages j.s).1
  have rm := Ext.room C.fund
  have wf := Ext.wing_far on.1
  have wf' := on.2
  have sites := fun k kQ => A D k kQ
  -- the strip from r on
  have rN : r+(n-r) ≤ N := by omega
  have C' : Clean j z (a+r) (n-r) := C.part rN
  have A' : armSites j z (a+r) (n-r) := fun b k kQ => site_trunc (A.shift (r := r) (by omega) b k kQ) (by omega)
  have sh (i : ℕ) : date (a+r) i = date a (r+i) := SteadyBirth.date_shift ..
  have dry' : j.rimClear z lo (date (a+r) (n-r)) := fun x rx v h h' => dry x rx v h (h'.trans (by rw [sh]; exact date_le.mpr rN))
  have l' : lo+j.s.high < date (a+r) 0 := l.trans_le (by rw [sh]; exact date_le.mpr (by omega))
  have on_sh (m i : ℕ) : Ext.onAt j (endOf j z D) D (a+r) m i ↔ Ext.onAt j (endOf j z D) D a m (r+i) := by unfold Ext.onAt; rw [sh]
  have root_sh (i : ℕ) : Ext.rootAt j (endOf j z D) D (a+r) i ↔ Ext.rootAt j (endOf j z D) D a (r+i) := by unfold Ext.rootAt; rw [sh]
  have age_sh (m i : ℕ) : Ext.ageAt j (endOf j z D) D (a+r) m i = Ext.ageAt j (endOf j z D) D a m (r+i) := by unfold Ext.ageAt; rw [sh]
  obtain ⟨n₁,l1,l2,low⟩ := C'.low_date A' dry' l' K wide (by omega) D
  have hi := arms_low (fun k kQ => A' D k kQ) l1 low (n := n-r) (by omega) le_rfl (fun i _ y h => by
    rw [age_sh]; exact root (r+i) (by omega) (by omega) ((root_sh i).mp h)) (n-r) (by omega) le_rfl m
    ((on_sh m _).mpr (by rwa [show r+(n-r) = n by omega]))
  rw [age_sh,show r+(n-r) = n by omega] at hi
  have S := sites m (by omega)
  -- the cell was not there at n₀, or on another address
  have key : ¬Ext.wing j (Ext.spot j (endOf j z D) D (m:ℤ)) D (date a n₀) ∨ growAt j.s < Ext.ageOf j (Ext.spot j (endOf j z D) D (m:ℤ)) (date a n) := by
    by_cases st : ∀ i, n₀ ≤ i → i ≤ n → Ext.wing j (Ext.spot j (endOf j z D) D (m:ℤ)) D (date a i)
    · left
      intro w
      have e := (S.keeps (m := n₀) (n := n) (by omega) nN fun i x y => Ext.wing_arm (st i x y)).1
      refine none m ⟨w,?_⟩
      have e' : (j.data (Ext.spot j (endOf j z D) D (m:ℤ)) (date a n₀)).repair.addr.val =
        (j.data (Ext.spot j (endOf j z D) D (m:ℤ)) (date a n)).repair.addr.val := e
      rw [e']; exact on.2
    · right
      push Not at st
      obtain ⟨i,i0,iN,no⟩ := st
      exact growth_high S (by omega) no iN nN gr
  have h := key.elim (fun no => growth_high S early no (by omega) nN gr) id
  unfold Ext.ageAt at hi
  omega

#print axioms Clean.no_growth

end
end Gacs.Paper.SteadyBirth
