module

public import Channel.Hushed
public import Channel.Standrun
public import Channel.Staysbald
public import Cont.Rootfrom
public import Cont.Hush

/-! §21.4. **Without the flag in the growth ages there is no growth.** -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z : ℤ} {a N n m i s w₀ n₀ : ℕ} {lo : Time} {D b : Bool}

/-- A wish for an arm cell is not touched by the repair record. -/
theorem raw_wish {s : Level} {d : Control.D s} (w : (d.wish b).extension D) : d.repair.wish b = d.wish b := by
  change (if d.wish b = .member ∧ ¬d.liveBid b then Kind.latent else d.wish b) = _
  refine ite_eq_right fun h => ?_
  rcases w with e|e <;> rw [h.1] at e <;> exact Kind.noConfusion e

namespace Upstand
variable (S : Upstand j z lo a w₀ N)
include S

/-- The end cell without the flag in its growth ages gives no growth wish. -/
theorem no_growth_wish (h : w₀ ≤ m) (mi : m+2*highN j.s ≤ i) (iN : i ≤ N) (no : ∀ q, m ≤ q → q ≤ i → ¬ripeFlag j z a b q) :
    (j.data (pt j z (endAddr j.s b)) (date a i)).wish b ≠ .growth b := by
  have R := S.run h iN
  obtain ⟨on,_,en⟩ := end_on j.s b
  have pl : Nineteen.place j.s z (endIx j.s b) = pt j z (endAddr j.s b) := by rw [pt_place,en]
  have e2 : date a m+2*j.s.high ≤ date a i := by
    refine le_trans (le_of_eq ?_) (date_le.mpr mi)
    rw [date_add,Nat.cast_mul,high_cast]; push_cast; rfl
  have up : j.M.P.upper = j.s.high := rfl
  have main := R.holds on (P := fun v => ((j.cell v).2).wish b ≠ .growth b) (c := date a m+j.M.P.upper) (e := date a i) (q := date a i)
    le_self_add le_rfl (fun t ct th sw w => by
      obtain ⟨u,ul,ut,_,_,f⟩ := R.call on ct.le th sw
      have lv : ((j.cell (j.h (Nineteen.place j.s z (endIx j.s b)) t)).2).kind.live := by
        rw [R.mem (le_self_add.trans ct.le) th on]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩
      have g := wish_grows (dir := b) f lv ((raw_wish (D := b) (.inr w)).trans w)
      obtain ⟨q,q0,q1,_,same⟩ := at_date (j := j) ul.le (ut.le.trans th)
      have e : j.data (Nineteen.place j.s z (endIx j.s b)) u = j.data (pt j z (endAddr j.s b)) (date a q) := by
        rw [← pl]; exact congrArg (fun v => (j.cell v).2) (same _)
      have g1 : growAt j.s < (j.data (Nineteen.place j.s z (endIx j.s b)) u).core.val.age.val := g.1
      have g2 : (j.data (Nineteen.place j.s z (endIx j.s b)) u).core.val.age.val ≤ stopAt j.s := g.2.1
      have g3 : (j.data (Nineteen.place j.s z (endIx j.s b)) u).core.val.growing b = true := g.2.2.1
      rw [e] at g1 g2 g3
      exact no q q0 q1 ⟨g1,g2,g3⟩) (by rw [add_assoc,← two_mul,up]; exact e2) le_rfl
  rw [← pl]
  exact main

/-- **No growth cell on a side** which was bald once, `bareN` dates after the flag was last on in the growth ages. -/
theorem no_growth_flag (n0s : n₀ ≤ s) (early : highN j.s ≤ n₀) (none : ∀ c, ¬Ext.onAt j (endOf j z D) D a c n₀)
    (late : s+bareN j ≤ n) (nN : n ≤ N) (no : ∀ q, s ≤ q → q ≤ n → ¬ripeFlag j z a D q) (c : ℕ)
    (on : Ext.onAt j (endOf j z D) D a c n) : (j.data (Ext.spot j (endOf j z D) D (c:ℤ)) (date a n)).kind ≠ .growth D := by
  intro gr
  have q := (stages j.s).1
  have wf := Ext.wing_far on.1
  have wf' := on.2
  have X := S.A D c (by omega)
  have key : ¬Ext.wing j (Ext.spot j (endOf j z D) D (c:ℤ)) D (date a n₀) ∨ growAt j.s < Ext.ageOf j (Ext.spot j (endOf j z D) D (c:ℤ)) (date a n) := by
    by_cases st : ∀ i, n₀ ≤ i → i ≤ n → Ext.wing j (Ext.spot j (endOf j z D) D (c:ℤ)) D (date a i)
    · left
      intro w
      have e := (X.keeps (m := n₀) (n := n) (by omega) nN fun i x y => Ext.wing_arm (st i x y)).1
      refine none c ⟨w,?_⟩
      have e' : (j.data (Ext.spot j (endOf j z D) D (c:ℤ)) (date a n₀)).repair.addr.val =
        (j.data (Ext.spot j (endOf j z D) D (c:ℤ)) (date a n)).repair.addr.val := e
      rw [e']; exact on.2
    · right
      push Not at st
      obtain ⟨i,i0,iN,no⟩ := st
      exact growth_high X (by omega) no iN nN gr
  have h := key.elim (fun no => growth_high X early no (by omega) nN gr) id
  have sh (i : ℕ) : date (a+s) i = date a (s+i) := SteadyBirth.date_shift ..
  have rN : s+(n-s) ≤ N := by omega
  have en : date (a+s) (n-s) = date a n := by rw [sh]; congr 1; omega
  obtain ⟨q,_,q2,_,q4,q5,q6⟩ := (S.C.part rN).root_from (fun b k kQ => site_trunc (S.A.shift (r := s) (by omega) b k kQ) (by omega))
    (fun x rx v h h' => S.dry x rx v h (h'.trans (by rw [sh]; exact date_le.mpr rN)))
    (S.l.trans_le (by rw [sh]; exact date_le.mpr (by omega))) S.K S.wide (D := D) (n := n-s) (m := c) (by omega) le_rfl
    (by unfold Ext.onAt at on ⊢; rwa [en])
    (by unfold Ext.ageAt; rw [en]; omega)
  refine no (s+q) (by omega) (by omega) ⟨?_,?_,?_⟩
  · have := q4; unfold rowAge at this ⊢; rwa [sh] at this
  · have := q5; unfold rowAge at this ⊢; rwa [sh] at this
  · rwa [sh] at q6

end Upstand
end
end Gacs.Paper.SteadyBirth
