module

public import Cont.Limbhot

/-! **What a young arm on clean ground gets from outside.** The parts of `Outside` which hold on a clean strip: no due order to
extend over an arm which comes from the left, no expired residence, no retire bit, and no member offer across the root while the
root row stands. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z o : ℤ} {a N n m q : ℕ} {t lo : Time} {D : Bool}

/-- No order to extend beats a growth cell from the left. -/
theorem grow_ext {x : ℤ} (g : (j.data x t).kind = .growth true) (dir f : Bool) : ¬dueExt (j.readControl x t) dir f := by
  intro due
  have less := due.1.2.2.1.1
  have wi := due.1.2.2.2.1
  change stronger dir (((front (j.readControl x t)).side dir).wish (!dir)) _ at less
  rw [wi] at less
  have ck : (front (j.readControl x t)).center.kind = .growth true := g
  rw [ck] at less
  cases dir <;> cases f <;> revert less <;> simp [stronger,Fourteen.ext,Kind.strength]

/-- **No member offer comes across a standing root.** -/
theorem root_offer (c : (limb j z a D 0 n).kind = .member) (ad : (limb j z a D 0 n).addr.val = pit j D 0+sign D*j.s.Q)
    (on : (limb j z a D 1 n).kind.live) : ¬Seventeen.offer (read (j.readControl (pt j z (pit j D 1)) (date a n))) (!D) := by
  intro of
  have gv := of.1
  have m : ((j.readControl (pt j z (pit j D 1)) (date a n)).side (!D)).2.kind = .member := gv.1
  obtain ⟨y,ny,sd⟩ := side_seen (j := j) (x := pt j z (pit j D 1)) (u := date a n) (dir := !D) (by rw [m]; simp)
  have ly : (j.A.F (j.A.h y (date a n))).kind.live := by
    have : (j.data y (date a n)).kind = .member := by rw [← sd]; exact m
    rw [show (j.A.F (j.A.h y (date a n))).kind = .member from this]
    exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩
  have lr : (j.A.F (j.A.h (pt j z (pit j D 0)) (date a n))).kind.live := by
    rw [show (j.A.F (j.A.h (pt j z (pit j D 0)) (date a n))).kind = .member from c]
    exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩
  have B0 : 0 < j.s.B := by have := j.A.M.width; exact this
  have e : y = pt j z (pit j D 0) := by
    by_contra ne
    have far : (j.s.B:ℤ) ≤ |y-pt j z (pit j D 0)| := by
      by_contra near
      exact ne (live_apart ly lr (not_le.mp near))
    have far1 : (j.s.B:ℤ) ≤ |y-pt j z (pit j D 1)| := by
      by_contra near
      have h : y = pt j z (pit j D 1) := live_apart ly on (not_le.mp near)
      unfold Ten.nearSide at ny
      cases D <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true] at ny <;> omega
    unfold Ten.nearSide at ny
    have e1 : pt j z (pit j D 1) = pt j z (pit j D 0)+sign D*j.s.B := by
      unfold pt; rw [show (1:ℕ) = 0+1 from rfl,pit_next]; ring
    rw [e1] at ny far1
    cases D <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true,sign] at ny far1
    all_goals
      rcases abs_cases (y-pt j z (pit j _ 0)) with ⟨h,_⟩|⟨h,_⟩ <;> rw [h] at far <;>
      rcases le_abs.mp far1 with h1|h1 <;> omega
  subst e
  refine gv.2.1 (.inl ⟨m,?_⟩)
  change endCell (!!D) ((j.readControl (pt j z (pit j D 1)) (date a n)).side (!D)).2.repair.toHead
  rw [sd,Bool.not_not]
  change ((j.data (pt j z (pit j D 0)) (date a n)).repair.addr.val:ℤ)%(j.s.Q:ℤ) = endAddr j.s D
  have ad' : ((j.data (pt j z (pit j D 0)) (date a n)).repair.addr.val:ℤ) = pit j D 0+sign D*j.s.Q := ad
  have two := two_le j
  rw [ad']
  cases D <;> simp only [pit,sign,endAddr,Bool.false_eq_true,ite_false,ite_true]
  · simp
  · rw [show ((0:ℕ):ℤ)-1+1*(j.s.Q:ℤ) = (j.s.Q:ℤ)-1 by push_cast; ring]
    exact Int.emod_eq_of_lt (by omega) (by omega)

section strip
variable (P : Clean j o a N) (A : armSites j o a N) (dry : j.rimClear o lo (date a N)) (l : lo+j.s.high < date a 0)
    (K : 4096 ≤ j.s.plan.K) (wide : 160000000000000000 ≤ j.s.Q) (ez : z = pt j o (sign D*j.s.Q))
include P A dry l K wide ez

omit P A dry l K wide in
theorem root_end : pt j z (pit j D 0) = endOf j o D := by
  rw [ez]
  unfold endOf pt
  cases D <;> simp only [pit,sign,Bool.false_eq_true,ite_false,ite_true] <;> push_cast <;> ring

/-- **A young arm cell carries no retire bit.** -/
theorem Clean.limb_plain (late : bareN j ≤ n) (nN : n ≤ N) (x : limbArm j z a D m n) : (limb j z a D m n).doomed = false := by
  have on := x.ext
  have high : growAt j.s-j.s.Q < Ext.ageAt j (pt j z (pit j D 0)) D a m n := by rw [limb_ext]; have := x.2.2; omega
  rw [root_end ez] at on high
  have h := P.flags A dry l K wide late nN on high
  rw [← root_end ez,pit_spot] at h
  exact h.2

/-- **The timer of a young arm cell is not expired.** -/
theorem Clean.limb_unspent (C : Clean j z a N) (size : N ≤ 5000000000000000*(j.s.Q*lowN j.s)) (late : bareN j ≤ n) (nN : n ≤ N)
    (m1 : 1 ≤ m) (mQ : m ≤ j.s.Q) (x : limbArm j z a D m n) :
    ¬(j.readControl (pt j z (pit j D m)) (date a n)).center.2.expired := by
  have U1 := (period_size P.fund K).1
  have g := grow_place P.fund
  have g2 : stopAt j.s = j.s.U-10200000000*j.s.Q := rfl
  have Q1 := (stages j.s).1
  obtain ⟨k0,kQ⟩ := pit_body (j := j) (D := D) m1 mQ
  generalize hk : pit j D m = k at *
  have xk : (j.data (pt j z k) (date a n)).kind = .growth D := by rw [← hk]; exact x.1
  have xa : rawAt j (pt j z k) (date a n) = k+sign D*j.s.Q := by rw [← hk]; exact x.2.1
  have xo : arm j (pt j z k) (date a n) := by
    have e : (j.A.F (j.A.h (pt j z k) (date a n))).kind = .growth D := xk
    exact ⟨by rw [e]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩,by rw [e]; exact fun h => Kind.noConfusion h⟩
  have S := C.rowsites k k0 kQ
  obtain ⟨n₁,_,n1,low⟩ := P.low_date A dry l K wide (late.trans nN) D
  obtain ⟨f,fn,all,st⟩ := run_start (P := fun i => arm j (pt j z k) (date a i)) xo
  obtain ⟨m,hm⟩ : ∃ m, m = max f n₁ := ⟨_,rfl⟩
  have mn : m ≤ n := by omega
  have all' : ∀ i, m ≤ i → i ≤ n → arm j (pt j z k) (date a i) := fun i h h' => all i (by omega) h'
  have ages : ageOf j (pt j z k) (date a m) ≤ stopAt j.s := by
    rcases le_or_gt f n₁ with h|h
    · obtain rfl : m = n₁ := by omega
      have kd := S.kind_keep mn nN all'
      have ad := (S.keeps mn nN all').1
      have w : (j.data (pt j z k) (date a m)).kind = .growth D := kd.trans xk
      have O := stem_on ez k0 kQ (by rw [w]; exact .inr rfl) (ad.trans xa)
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
