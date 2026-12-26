module

public import Cont.Rootfrom
public import Cont.Lowarmb
public import Cont.Commonflag

/-! **A growth cell shows a sender in full.** Late in a clean strip each growth cell of an arm, and each flagged end cell in its growth ages,
belongs to a row with a paid stretch, whose cells all carry the growth flag from Process on, and which ends within `earlyN` dates of the
root date. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Stage.Pending Stage.Doom Fifteen Gap15 Control WorkBand WorkBand.Cycle
open scoped Classical ENNReal
noncomputable section

/-- The row z casts toward D: the date q lies in its stretch from m to i, near the end, and the row carries the growth flag. -/
def casts {p : Design} {d : ℝ} (j : Stage p d) (z : ℤ) (a : ℕ) (D : Bool) (q m i : ℕ) : Prop := rides j z a q m i ∧ i < q+earlyN j ∧
  ∀ t ∈ Set.Icc (date a m) (date a i), ∀ k < j.s.Q, j.s.process < Ballot.ageAt j (Nineteen.place j.s z k) t →
    (j.cell (j.h (Nineteen.place j.s z k) t)).2.core.val.growing D = true

variable (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {z : ℤ} {lo : Time} {a N n k : ℕ} {D : Bool}

/-- **A flagged end cell in its growth ages belongs to a sender.** -/
theorem Clean.rival_root (C : Clean j z a N) (A : armSites j z a N) (K : 4096 ≤ j.s.plan.K) (R : 10000000000000000 ≤ j.s.plan.R)
    (LO : openLoose j) (wide : 160000000000000000 ≤ j.s.Q)
    (clear : j.clearBand z lo (splitEnd j.s (date a N))) (l : lo+56000001*j.s.high ≤ date a 0)
    (long : convN j+shortN j+4*highN j.s ≤ n) (long' : openN j+5002*(j.s.Q*highN j.s) ≤ n ∨ ∀ i ≤ 3*highN j.s, bare j z (date a i))
    (room : n+earlyN j ≤ N) (c : claim j z (endAddr j.s D) (date a n)) (g1 : growAt j.s < rowAge j z a (endAddr j.s D) n)
    (g2 : rowAge j z a (endAddr j.s D) n ≤ stopAt j.s)
    (gr : (j.data (pt j z (endAddr j.s D)) (date a n)).core.val.growing D = true) : ∃ m i, casts j z a D n m i ∧ i ≤ N := by
  have two := (stages j.s).1
  have size := (period_size C.fund K).1
  have sw : stopAt j.s = j.s.U-10200000000*j.s.Q := rfl
  have ew : growAt j.s = stopAt j.s-3000000000*j.s.Q := rfl
  obtain ⟨m,i,ri,iN⟩ := C.ride g A K R LO wide clear l long long' room c g1 (by omega)
  obtain ⟨m3,mn,ni,ir,on,b,paid,up⟩ := id ri
  obtain ⟨eQ,_,en⟩ := end_on j.s D
  have e1 : heightAt j z (endIx j.s D) (date a n) = rowAge j z a (endAddr j.s D) n := by
    change rowAge j z a ((endIx j.s D:ℕ):ℤ) n = _
    rw [en]
  refine ⟨m,i,⟨ri,?_,?_⟩,iN⟩
  · by_contra! far
    have ex : earlyN j = (132*13200000001+2000)*(j.s.Q*highN j.s) := rfl
    have HX : 210*highN j.s ≤ j.s.Q*highN j.s := Nat.mul_le_mul_right _ two
    have ec (c : ℕ) : date a (m+c*highN j.s) = date a m+(c:Time)*j.s.high := by rw [date_add]; push_cast; rw [high_cast]
    have Ci : Clean j z a i := by have := C.part (m := 0) (n := i) (by omega); rwa [Nat.add_zero] at this
    have := not_soon b Ci (fun b k kQ => site_trunc (A b k kQ) (by omega)) size (r := m+2818*highN j.s)
      (by rw [ec]; norm_num) (by rw [ec]; push_cast; gcongr; norm_num) le_rfl far eQ (by omega) (date a n) (date_le.mpr mn) le_rfl
    omega
  · refine common_flags j b (k := D) (t₀ := date a n) ⟨date_le.mpr mn,date_le.mpr ni⟩ eQ ?_ ?_
    · change j.s.process < heightAt j z (endIx j.s D) (date a n)
      rw [e1]
      exact (le_self_add.trans C.fund.fit.1).trans_lt g1
    · have : Nineteen.place j.s z (endIx j.s D) = pt j z (endAddr j.s D) := by rw [pt_place,en]
      rw [this]
      exact gr

/-- The end cell of the row z is a sender toward D in its growth ages. -/
def asking {p : Design} {d : ℝ} (j : Stage p d) (z : ℤ) (a : ℕ) (D : Bool) (q : ℕ) : Prop := claim j z (endAddr j.s D) (date a q) ∧
  growAt j.s < rowAge j z a (endAddr j.s D) q ∧ rowAge j z a (endAddr j.s D) q ≤ stopAt j.s ∧
  (j.data (pt j z (endAddr j.s D)) (date a q)).core.val.growing D = true

/-- **A growth cell of an arm comes from a sending end cell.** -/
theorem Clean.arm_root (C : Clean j z a N) (A : armSites j z a N) (K : 4096 ≤ j.s.plan.K)
    (LO : openLoose j) (wide : 160000000000000000 ≤ j.s.Q)
    (clear : j.clearBand z lo (splitEnd j.s (date a N))) (l : lo+56000001*j.s.high ≤ date a 0)
    (long : convN j+shortN j+ripeN j+bareN j+6000*(j.s.Q*highN j.s) ≤ n)
    (room : n+earlyN j ≤ N) (on : Ext.onAt j (endOf j z D) D a k n)
    (gr : (j.data (Ext.spot j (endOf j z D) D (k:ℤ)) (date a n)).kind = .growth D) : ∃ q, n ≤ q+bareN j ∧ q ≤ n ∧ asking j z a D q := by
  have H := highN_pos j
  have two := (stages j.s).1
  have HX : 210*highN j.s ≤ j.s.Q*highN j.s := Nat.mul_le_mul_right _ two
  have h0 : 0 < j.s.high := by rw [← high_cast]; exact_mod_cast H
  have H1 : lo+j.s.high < date a 0 := by
    refine lt_of_lt_of_le ?_ l
    exact add_lt_add_right (by simpa using (mul_lt_mul_of_pos_right (by norm_num : (1:Time) < 56000001) h0)) lo
  have band : j.clearBand z lo (date a N) := clearBand_mono clear le_rfl (FinishSpan.end_later j.s (date a N))
  have dry : j.rimClear z lo (date a N) := j.outer_rim band
  have ew : growAt j.s = stopAt j.s-3000000000*j.s.Q := rfl
  have gp := grow_place C.fund
  have kQ : k ≤ j.s.Q := by
    have far := (Ext.wing_far on.1).2
    rw [on.2] at far
    exact_mod_cast far
  by_cases high : growAt j.s-j.s.Q < Ext.ageAt j (endOf j z D) D a k n
  · obtain ⟨r,hr⟩ : ∃ r, n = r+bareN j := ⟨n-bareN j,by omega⟩
    have C3 : Clean j z (a+r) (bareN j) := C.part (by omega)
    have A3 : armSites j z (a+r) (bareN j) := fun b k kQ => site_trunc (A.shift (r := r) (by omega) b k kQ) (by omega)
    obtain ⟨q,q1,q2,c,g1,g2,fl⟩ := C3.root_from (lo := lo) (D := D) (m := k) (n := bareN j) A3
      (fun x q v l h => dry x q v l (h.trans (by rw [date_shift]; exact date_le.mpr (by omega))))
      (H1.trans_le (by rw [date_shift]; exact date_le.mpr (by omega))) K wide le_rfl le_rfl
      (by unfold Ext.onAt at on ⊢; rwa [date_shift,← hr]) (by unfold Ext.ageAt at high ⊢; rwa [date_shift,← hr])
    unfold rowAge at g1 g2
    rw [date_shift] at c g1 g2 fl
    exact ⟨r+q,by omega,by omega,c,g1,g2,fl⟩
  exfalso
  have S := A D k (by omega)
  obtain ⟨f,fn,all,st⟩ := run_start (P := fun i => Ext.wing j (Ext.spot j (endOf j z D) D (k:ℤ)) D (date a i)) on.1
  have held : ∀ i, f ≤ i → i ≤ n → Ext.onAt j (endOf j z D) D a k i ∧ Ext.ageAt j (endOf j z D) D a k i ≤ Ext.ageAt j (endOf j z D) D a k n := by
    intro i x y
    have e := S.keeps y (by omega) fun q u v => Ext.wing_arm (all q (by omega) v)
    have e' : (j.data (Ext.spot j (endOf j z D) D (k:ℤ)) (date a i)).repair.addr.val =
      (j.data (Ext.spot j (endOf j z D) D (k:ℤ)) (date a n)).repair.addr.val := e.1
    exact ⟨⟨all i x y,by rw [e']; exact on.2⟩,e.2⟩
  have Cn : Clean j z a n := by have := C.part (m := 0) (n := n) (by omega); rwa [Nat.add_zero] at this
  rcases Nat.eq_zero_or_pos f with rfl|pos
  · refine Cn.no_arm_low g (fun b k kQ => site_trunc (A b k kQ) (by omega)) LO K wide
      (clearBand_mono band le_rfl (date_le.mpr (by omega))) l (by omega) kQ (D := D) fun i iN => ?_
    have := held i (Nat.zero_le _) iN
    exact ⟨this.1,by omega⟩
  · obtain ⟨f,rfl⟩ : ∃ f', f = f'+1 := ⟨f-1,by omega⟩
    have old := st.resolve_left (by omega)
    rw [Nat.add_sub_cancel] at old
    have S' : Site j (Ext.spot j (endOf j z D) D (k:ℤ)) a N := ⟨S.fund,S.warm,S.tests⟩
    have kd := S'.kind_keep (m := f+1) (n := n) fn (by omega) fun i x y => Ext.wing_arm (all i x y)
    obtain ⟨u,r,gv,_⟩ := S.flags (n := f) (by omega) old (Eq.trans kd gr)
    have g2 := (gv.grow (Eq.trans kd gr)).2
    rw [gv.age] at g2
    change growAt j.s < Ext.ageAt j (endOf j z D) D a k (f+1) at g2
    have := (held (f+1) le_rfl fn).2
    omega

/-- **A growth cell of an arm belongs to a sender.** -/
theorem Clean.rival_arm (C : Clean j z a N) (A : armSites j z a N) (K : 4096 ≤ j.s.plan.K) (R : 10000000000000000 ≤ j.s.plan.R)
    (LO : openLoose j) (wide : 160000000000000000 ≤ j.s.Q)
    (clear : j.clearBand z lo (splitEnd j.s (date a N))) (l : lo+56000001*j.s.high ≤ date a 0)
    (long : convN j+shortN j+ripeN j+bareN j+6000*(j.s.Q*highN j.s) ≤ n)
    (room : n+earlyN j ≤ N) (on : Ext.onAt j (endOf j z D) D a k n)
    (gr : (j.data (Ext.spot j (endOf j z D) D (k:ℤ)) (date a n)).kind = .growth D) : ∃ q m i, n ≤ q+bareN j ∧ q ≤ n ∧ casts j z a D q m i := by
  have H := highN_pos j
  have HX : 210*highN j.s ≤ j.s.Q*highN j.s := Nat.mul_le_mul_right _ (stages j.s).1
  have op := (outset_time (j := j) wide (period_size C.fund K).1).2.2
  obtain ⟨q,q1,q2,c,g1,g2,fl⟩ := C.arm_root g A K LO wide clear l long room on gr
  obtain ⟨m,i,x,_⟩ := C.rival_root g A K R LO wide clear l (n := q) (by omega) (.inl (by omega)) (by omega) c g1 g2 fl
  exact ⟨q,m,i,q1,q2,x⟩

end
end Gacs.Paper.SteadyBirth
