module

public import Cont.Lowarm

/-! **A late arm cell comes from a flagged end cell of its row.** As `Clean.flags`, back to the root: each arm cell above the gap was written
by the inner one, down to the end member of the row. That member asked for growth, with its growth flag on and an age between `growAt` and
`stopAt`. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z : ℤ} {a N n n' m : ℕ} {lo : Time} {D : Bool}

/-- The end cell of the row z was a sender toward D at some date up to n. -/
def rooted (j : Stage p d) (z : ℤ) (a : ℕ) (D : Bool) (n : ℕ) : Prop := ∃ q, highN j.s ≤ q ∧ q ≤ n ∧ claim j z (endAddr j.s D) (date a q) ∧
  growAt j.s < rowAge j z a (endAddr j.s D) q ∧ rowAge j z a (endAddr j.s D) q ≤ stopAt j.s ∧
  (j.data (pt j z (endAddr j.s D)) (date a q)).core.val.growing D = true

theorem rooted.mono (h : rooted j z a D n) (le : n ≤ n') : rooted j z a D n' := by
  obtain ⟨q,q1,q2,r⟩ := h
  exact ⟨q,q1,q2.trans le,r⟩

/-- **An arm cell above the gap goes back to the end cell of its row**, which asked for growth in its growth ages with the flag on. -/
theorem Clean.root_from (C : Clean j z a N) (A : armSites j z a N) (dry : j.rimClear z lo (date a N)) (l : lo+j.s.high < date a 0)
    (K : 4096 ≤ j.s.plan.K) (wide : 160000000000000000 ≤ j.s.Q) (late : bareN j ≤ n) (nN : n ≤ N)
    (on : Ext.onAt j (endOf j z D) D a m n) (high : growAt j.s-j.s.Q < Ext.ageAt j (endOf j z D) D a m n) :
    rooted j z a D n := by
  have F := C.fund
  have rm := Ext.room F
  have g := grow_place F
  have Q1 := (stages j.s).1
  have H1 : 1 ≤ highN j.s := (low_pos j.s).trans_le (low_high j.s)
  obtain ⟨n₁,l1,l2,low⟩ := C.low_date A dry l K wide (late.trans nN) D
  have E1 : 266*highN j.s ≤ j.s.Q*(266*highN j.s) := Nat.le_mul_of_pos_left _ (by omega)
  have sites := fun k kQ => A D k kQ
  have chan := fun n (nn : n₁ ≤ n) (nN : n ≤ N) => channels_low sites (n₁ := n₁) (by omega) (low n₁ (by omega) le_rfl) nn nN
  have main : ∀ n, n₁ ≤ n → n ≤ N → ∀ m, Ext.onAt j (endOf j z D) D a m n →
      growAt j.s-j.s.Q < Ext.ageAt j (endOf j z D) D a m n → rooted j z a D n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro nn nN m on high
    rcases Nat.eq_or_lt_of_le nn with rfl|nn'
    · exact absurd (low n₁ (by omega) le_rfl m on) (by omega)
    obtain ⟨n,rfl⟩ : ∃ r, n = r+1 := ⟨n-1,by omega⟩
    have gr : (j.data (Ext.spot j (endOf j z D) D (m:ℤ)) (date a (n+1))).kind = .growth D := by
      rcases on.1 with ch|gr
      · exact absurd (chan (n+1) nn nN m on ch) (by omega)
      · exact gr
    have wf := Ext.wing_far on.1
    have wf' := on.2
    have S := sites m (by omega)
    by_cases old : Ext.wing j (Ext.spot j (endOf j z D) D (m:ℤ)) D (date a n)
    · have both : ∀ i, n ≤ i → i ≤ n+1 → arm j (Ext.spot j (endOf j z D) D (m:ℤ)) (date a i) := fun i x y => by
        rcases (by omega : i = n ∨ i = n+1) with rfl|rfl
        · exact Ext.wing_arm old
        · exact Ext.wing_arm on.1
      have ad := (S.keeps (m := n) (n := n+1) (by omega) nN fun i x y => both i x y).1
      have on0 : Ext.onAt j (endOf j z D) D a m n := ⟨old,by
        have ad' : ((j.data (Ext.spot j (endOf j z D) D (m:ℤ)) (date a n)).repair.addr.val:ℤ) =
          (j.data (Ext.spot j (endOf j z D) D (m:ℤ)) (date a (n+1))).repair.addr.val := ad
        rw [ad']; exact on.2⟩
      have S' : Site j (Ext.spot j (endOf j z D) D (m:ℤ)) a N := ⟨S.fund,S.warm,S.tests⟩
      have kd := S'.kind_keep (m := n) (n := n+1) (by omega) nN both
      have gr0 : (j.data (Ext.spot j (endOf j z D) D (m:ℤ)) (date a n)).kind = .growth D := Eq.trans kd gr
      have a1 := Ext.gap_empty sites (by omega) (by omega) on0
      have a2 := S.single nN (Ext.wing_arm old) (Ext.wing_arm on.1)
      have fl := ih n (by omega) (by omega) (by omega) m on0 (by unfold Ext.ageAt at *; omega)
      exact fl.mono (Nat.le_succ n)
    · obtain ⟨u,r,gv,_⟩ := S.flags nN old gr
      have yng := S.young nN (fun h => old (by
        have S' : Site j (Ext.spot j (endOf j z D) D (m:ℤ)) a N := ⟨S.fund,S.warm,S.tests⟩
        have kd := S'.kind_keep (m := n) (n := n+1) (by omega) nN fun i x y => by
          rcases (by omega : i = n ∨ i = n+1) with rfl|rfl
          · exact h
          · exact Ext.wing_arm on.1
        exact .inr (Eq.trans kd gr))) (Ext.wing_arm on.1)
      obtain ⟨q,q1,q2,_,st⟩ := read_floor r (by omega)
      rw [Ext.spot_in (by omega)] at gv
      have e : j.data (Ext.spot j (endOf j z D) D ((m-1:ℕ):ℤ)) u = j.data (Ext.spot j (endOf j z D) D ((m-1:ℕ):ℤ)) (date a q) :=
        congrArg (fun z => (j.cell z).2) (st _)
      have lv := gv.live
      have b := gv.body
      have ad := gv.addr
      obtain ⟨g1,g2⟩ := gv.grow gr
      rw [e] at lv b ad g1 g2
      have aw : away j.s D (j.data (Ext.spot j (endOf j z D) D ((m-1:ℕ):ℤ)) (date a q)).repair.addr.val = (m:ℤ)-1 := by
        rw [ad,Ext.away_in,on.2]
      have kk := Ext.kin_at (D := D) lv b (by omega)
      rcases Nat.lt_or_ge 1 m with m2|m1
      · have on' : Ext.onAt j (endOf j z D) D a (m-1) q := ⟨kk.1 (by omega),by omega⟩
        have hi : growAt j.s-j.s.Q < Ext.ageAt j (endOf j z D) D a (m-1) q := by
          change growAt j.s < Ext.ageAt j (endOf j z D) D a (m-1) q at g2
          omega
        have q3 : n₁ ≤ q := by
          by_contra! no
          exact absurd (low q (by omega) (by omega) _ on') (by omega)
        exact (ih q (by omega) q3 (by omega) (m-1) on' hi).mono (by omega)
      · obtain rfl : m = 1 := by omega
        obtain ⟨mb,ad'⟩ := kk.2 (by omega)
        have e0 : Ext.spot j (endOf j z D) D ((1-1:ℕ):ℤ) = pt j z (endAddr j.s D) := low_spot
        have ag := gv.age
        rw [e] at ag
        rw [e0] at mb ad' g1 g2 ag
        refine ⟨q,by omega,by omega,⟨mb,ad'⟩,g2,?_,g1⟩
        change (j.data (pt j z (endAddr j.s D)) (date a q)).repair.age.val ≤ _
        rw [ag]
        exact yng
  exact main n (by omega) nN m on high

end
end Gacs.Paper.SteadyBirth
