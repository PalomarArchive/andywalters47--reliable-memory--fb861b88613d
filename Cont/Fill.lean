module

public import Cont.Arc

/-! **An arm at the last age fills its whole target row.** So all conversions to one base happen within a short time, and
before them the row has no claim. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m c : ℕ} {t v : Time} {dir : Bool}

theorem burnt {x : ℤ} (S : Site j x a N) (mn : m+267*highN j.s ≤ n) (nN : n ≤ N)
    (all : ∀ i, m ≤ i → i ≤ n → arm j x (date a i)) : ageOf j x (date a m) ≠ j.s.U-1 := by
  intro last
  have := j.burn_time (S.checks nN all) (fun t h => by
    obtain ⟨i,l,e,_,s⟩ := grid_of (j := j) h.1 h.2
    change (j.A.F (j.A.h x t)).kind.live
    rw [s]; exact (all i l e).1) last (all n (by omega) le_rfl).2
  change date a n < date a m+267*((highN j.s:ℕ):Time) at this
  unfold date at this
  have : a+n < a+m+267*highN j.s := by exact_mod_cast this
  omega

/-- From a pitch to the next. -/
theorem Site.across (S : Site j (pt j z k) a N) (short : N ≤ 1300000000000*(j.s.Q*highN j.s)) (nN : n ≤ N)
    (on : aimed j z k (date a n)) (last : j.s.U ≤ ageOf j (pt j z k) (date a n)+1+c) (small : c+6 ≤ 1000000*j.s.Q)
    (late : 533*highN j.s ≤ n) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (l0 : 0 ≤ mate k dir) (lQ : mate k dir < j.s.Q) :
    ∃ i, i ≤ n ∧ n ≤ i+533*highN j.s ∧ aimed j z (mate k dir) (date a i) ∧
      j.s.U ≤ ageOf j (pt j z (mate k dir)) (date a i)+1+(c+6) := by
  have all := S.veteran short nN on.1 last (by omega)
  have two := two_le j
  have hp := (low_pos j.s).trans_le (low_high j.s)
  have cut : j.s.U = stopAt j.s+10200000000*j.s.Q := (Gap15.funded.fit S.fund).2.2 |> fun h => by
    simpa [shrinkAges] using h
  have ages (i : ℕ) (l : n ≤ i+533*highN j.s) (e : i ≤ n) : j.s.U ≤ ageOf j (pt j z k) (date a i)+1+(c+5) := by
    have sp := S.speed e nN fun q _ y => all q y
    have top := tread_low (j.data (pt j z k) (date a n))
    have bot := tread_high (j.data (pt j z k) (date a i))
    have r := ratio j.s
    unfold ageOf at last ⊢
    by_contra! far
    have gap : tread (j.data (pt j z k) (date a i))+660 ≤ tread (j.data (pt j z k) (date a n)) := by omega
    have := Nat.mul_le_mul_left (lowN j.s) gap
    simp only [mul_add] at this sp
    omega
  have same (i : ℕ) (e : i ≤ n) := S.keeps (m := i) e nN fun q _ y => all q y
  have idx (i : ℕ) (e : i ≤ n) : rawAt j (pt j z k) (date a i)%(j.s.Q:ℤ) = k := by rw [(same i e).1]; exact on.2
  have k1 : ¬endCell dir (atCell j.A ⟨pt j z k,date a (n-267*highN j.s)⟩).toHead := by
    intro h
    have h : rawAt j (pt j z k) (date a (n-267*highN j.s))%(j.s.Q:ℤ) = endAddr j.s dir := h
    rw [idx _ (by omega)] at h
    unfold endAddr at h
    cases dir <;> simp only [mate,Bool.false_eq_true,ite_false,ite_true] at h l0 lQ <;> omega
  obtain ⟨i,mi,iN,kin⟩ := S.partner (m := n-533*highN j.s) (n := n-267*highN j.s) (dir := dir) (by omega) (by omega)
    (fun q _ y => all q (by omega)) (fun q x y => ⟨by have := ages q (by omega) (by omega); omega,by
      have ne := burnt S (m := q) (n := n) (by omega) nN fun r _ y => all r y
      have lt : ageOf j (pt j z k) (date a q) < j.s.U := (j.data (pt j z k) (date a q)).repair.age.isLt
      omega⟩) k1
  rw [near_mate] at kin
  have ai := ages i (by omega) (by omega)
  have ne := burnt S (m := i) (n := n) (by omega) nN fun r _ y => all r y
  have sib := kin.2.2.1.resolve_right (fun c => by
    rcases c.crossing with h|h
    · have := h.2.1
      change ageOf j (pt j z k) (date a i) = 0 at this
      omega
    · exact ne h.2.2)
  obtain ⟨time,addr,germ,_⟩ := sib
  have near : ageOf j (pt j z k) (date a i) ≤ ageOf j (pt j z (mate k dir)) (date a i)+1 := by
    rcases time with ⟨_,h⟩|⟨_,h⟩
    · exact h.2
    · exact h.1.trans (Nat.le_succ _)
  have me := all i (by omega)
  have ix := idx i (by omega)
  have pos : (0:ℤ) < j.s.Q := by omega
  have split := Int.emod_add_mul_ediv (rawAt j (pt j z k) (date a i)) (j.s.Q:ℤ)
  rw [ix] at split
  have addr' : rawAt j (pt j z (mate k dir)) (date a i) = mate k dir+(j.s.Q:ℤ)*(rawAt j (pt j z k) (date a i)/(j.s.Q:ℤ)) := by
    have e : rawAt j (pt j z (mate k dir)) (date a i) = rawAt j (pt j z k) (date a i)+Twelve.sign dir := addr
    rw [e]
    cases dir <;> simp only [mate,Twelve.sign,Bool.false_eq_true,ite_false,ite_true] <;> omega
  refine ⟨i,by omega,by omega,⟨⟨kin.2.1,fun mem => ?_⟩,?_⟩,by omega⟩
  · have mem : (atCell j.A ⟨pt j z (mate k dir),date a i⟩).kind = .member := mem
    have law := j.legal_read (pt j z k) (date a i)
    have law' := j.legal_read (pt j z (mate k dir)) (date a i)
    change Twelve.legal (atCell j.A ⟨pt j z k,date a i⟩).toHead at law
    change Twelve.legal (atCell j.A ⟨pt j z (mate k dir),date a i⟩).toHead at law'
    have in' : 0 ≤ rawAt j (pt j z (mate k dir)) (date a i) ∧ rawAt j (pt j z (mate k dir)) (date a i) < j.s.Q := by
      simp only [Twelve.legal,mem] at law'
      exact law'
    have zero : rawAt j (pt j z k) (date a i)/(j.s.Q:ℤ) = 0 := by
      rw [addr'] at in'
      generalize rawAt j (pt j z k) (date a i)/(j.s.Q:ℤ) = q at in'
      by_contra q0
      rcases lt_or_gt_of_ne q0 with h|h
      · have : (j.s.Q:ℤ)*q ≤ (j.s.Q:ℤ)*(-1) := mul_le_mul_of_nonneg_left (by omega) pos.le
        omega
      · have : (j.s.Q:ℤ)*1 ≤ (j.s.Q:ℤ)*q := mul_le_mul_of_nonneg_left (by omega) pos.le
        omega
    rw [zero,mul_zero,add_zero] at split
    have m1 : (atCell j.A ⟨pt j z k,date a i⟩).kind.live := me.1
    have m2 : (atCell j.A ⟨pt j z k,date a i⟩).kind ≠ .member := me.2
    have side (b : Bool) (h : Twelve.arm j.s b (rawAt j (pt j z k) (date a i))) : False := by
      rw [←split] at h
      cases b <;> simp only [Twelve.arm,Bool.false_eq_true,ite_false,ite_true] at h <;> omega
    cases g : (atCell j.A ⟨pt j z k,date a i⟩).kind with
    | vac => exact m1.1 g
    | latent => exact m1.2 g
    | germ => rw [germ.mp g] at mem; cases mem
    | member => exact m2 g
    | channel b => simp only [Twelve.legal,g] at law; exact side b law.2.1
    | growth b => simp only [Twelve.legal,g] at law; exact side b law.2
  · rw [addr',Int.add_mul_emod_self_left,Int.emod_eq_of_lt l0 lQ]

/-- Clean pitches of a whole row. -/
def Rowsites (j : Stage p d) (z : ℤ) (a N : ℕ) : Prop := ∀ k : ℤ, 0 ≤ k → k < j.s.Q → Site j (pt j z k) a N

/-- Along the row in one direction. -/
theorem Rowsites.along (R : Rowsites j z a N) (short : N ≤ 1300000000000*(j.s.Q*highN j.s)) (nN : n ≤ N)
    (on : aimed j z k (date a n)) (last : j.s.U ≤ ageOf j (pt j z k) (date a n)+1)
    (late : 533*(j.s.Q*highN j.s) ≤ n) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (dir : Bool) (r : ℕ) (rQ : r < j.s.Q)
    (l0 : 0 ≤ k+r*Twelve.sign dir) (lQ : k+r*Twelve.sign dir < j.s.Q) :
    ∃ i, i ≤ n ∧ n ≤ i+533*(r*highN j.s) ∧ aimed j z (k+r*Twelve.sign dir) (date a i) ∧
      j.s.U ≤ ageOf j (pt j z (k+r*Twelve.sign dir)) (date a i)+1+6*r := by
  induction r with
  | zero => exact ⟨n,le_rfl,by omega,by simpa using on,by simpa using last⟩
  | succ r ih =>
    have b : 0 ≤ k+r*Twelve.sign dir ∧ k+r*Twelve.sign dir < j.s.Q := by
      cases dir <;> simp only [Twelve.sign,Bool.false_eq_true,ite_false,ite_true] at l0 lQ ⊢ <;> push_cast at l0 lQ <;>
        constructor <;> omega
    obtain ⟨i,x,y,w,g⟩ := ih (by omega) b.1 b.2
    have e : k+((r+1:ℕ):ℤ)*Twelve.sign dir = mate (k+r*Twelve.sign dir) dir := by
      cases dir <;> simp only [mate,Twelve.sign,Bool.false_eq_true,ite_false,ite_true] <;> push_cast <;> ring
    rw [e] at l0 lQ ⊢
    have m1 := Nat.mul_le_mul_right (highN j.s) (show r+1 ≤ j.s.Q by omega)
    rw [Nat.add_mul,Nat.one_mul] at m1
    have S := R _ b.1 b.2
    have small : 6*r+6 ≤ 1000000*j.s.Q := by omega
    have late' : 533*highN j.s ≤ i := by omega
    obtain ⟨i',x',y',w',g'⟩ := S.across (c := 6*r) short (x.trans nN) w g small late' b.1 b.2 l0 lQ
    refine ⟨i',by omega,?_,w',by omega⟩
    rw [Nat.add_mul,Nat.one_mul]; omega

/-- **The whole row was aimed.** -/
theorem Rowsites.full (R : Rowsites j z a N) (short : N ≤ 1300000000000*(j.s.Q*highN j.s)) (nN : n ≤ N)
    (on : aimed j z k (date a n)) (last : j.s.U ≤ ageOf j (pt j z k) (date a n)+1)
    (k0 : 0 ≤ k) (kQ : k < j.s.Q) {l : ℤ} (l0 : 0 ≤ l) (lQ : l < j.s.Q) (mn : m+533*(j.s.Q*highN j.s) ≤ n) :
    aimed j z l (date a m) := by
  obtain ⟨dir,r,e,rQ⟩ : ∃ (dir : Bool) (r : ℕ), l = k+r*Twelve.sign dir ∧ r < j.s.Q := by
    rcases le_total k l with h|h
    · exact ⟨true,(l-k).toNat,by simp only [Twelve.sign,ite_true]; omega,by omega⟩
    · exact ⟨false,(k-l).toNat,by simp only [Twelve.sign,Bool.false_eq_true,ite_false]; omega,by omega⟩
  subst e
  obtain ⟨i,x,y,w,g⟩ := R.along short nN on last (by omega) k0 kQ dir r rQ l0 lQ
  have S := R _ l0 lQ
  have m1 := Nat.mul_le_mul_right (highN j.s) rQ.le
  have all := S.veteran short (by omega) w.1 g (by omega)
  exact ⟨all m (by omega),by
    rw [(S.keeps (m := m) (n := i) (by omega) (by omega) fun q _ y => all q y).1]; exact w.2⟩

end
end Gacs.Paper.SteadyBirth
