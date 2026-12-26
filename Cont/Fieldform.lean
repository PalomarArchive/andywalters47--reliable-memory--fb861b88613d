module

public import Cont.Latehits

/-! **The field `contested`, in its own form.** A sender bids for five periods from the real date a on, the tests around the target pass
for three, and no other body comes near. If two periods have gone by before a, then the target is born. The hypotheses on the machine
are collected in `Machine`. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control Kept132
open scoped Classical ENNReal
noncomputable section
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {x : ℤ} {l : Bool} {a : Time}

/-- What the proof asks of the machine: the candidate rules, the looser starting age, and the sizes. -/
structure Machine (j : Stage (Assembly.receiver.design g) g.val) : Prop where
  fund : funded j.s
  R4 : ordered j
  R5 : lateSafe j
  LO : openLoose j
  K : 4096 ≤ j.s.plan.K
  R : 10000000000000000 ≤ j.s.plan.R
  room : Lift21.wideEnough ≤ j.s.plan.R
  wide : 160000000000000000 ≤ j.s.Q
  law : ∃ Lw : Law j.s j.M, Lw.cell = j.cell

/-- **The target of a contested birth is born within five periods.** -/
theorem contested_birth (m : Machine j) (init : j.startBirth) (late : 2*j.s.next.high ≤ a)
    (tests : ∀ y, |y-x| ≤ 2*(j.s.next.B:ℤ) → ∀ b, a ≤ b → b ≤ a+3*j.s.next.high → guarded j.r j.h y b true)
    (empty : ∀ y, 0 < |y-x| → |y-x| < (j.s.next.B:ℤ) → ∀ v, a ≤ v → v ≤ a+5*j.s.next.high → ¬standing j.r j.h y v)
    (bids : ∀ t, a ≤ t → t ≤ a+5*j.s.next.high → offer j.r j.h x l t) :
    ∃ v, a ≤ v ∧ v ≤ a+5*j.s.next.high ∧ standing j.r j.h x v := by
  by_contra! none
  have pos := Fullwin.next_pos j
  have s1 : a ≤ (⌈a⌉₊:Time) := Nat.le_ceil a
  have s2 : (⌈a⌉₊:Time) < a+1 := Nat.ceil_lt_add_one zero_le
  have till (k : ℕ) (k1 : 1 ≤ k) : ((⌈a⌉₊+k*highN j.s.next-1:ℕ):Time) ≤ a+k*j.s.next.high := by
    have big : 1 ≤ k*highN j.s.next := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have e : ((⌈a⌉₊+k*highN j.s.next-1:ℕ):ℝ)+1 = (⌈a⌉₊:ℝ)+k*(highN j.s.next:ℝ) := by
      exact_mod_cast (by omega : ⌈a⌉₊+k*highN j.s.next-1+1 = ⌈a⌉₊+k*highN j.s.next)
    rw [← high_cast j.s.next,← NNReal.coe_le_coe]
    rw [← NNReal.coe_lt_coe] at s2
    simp only [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_natCast,NNReal.coe_one] at s2 ⊢
    linarith
  have five := till 5 (by norm_num)
  have three := till 3 (by norm_num)
  push_cast only [Nat.cast_ofNat] at five three
  refine Fullwin.late (j := j) (x := x) (l := l) (s := ⌈a⌉₊) (o := Ten.shift x l j.s.next.B)
    ⟨m.fund,m.R4,m.R5,m.LO,m.K,m.R,m.room,m.wide,init,m.law,rfl,fun t t1 t2 => bids t (s1.trans t1) (t2.trans five),?_,
      fun y n b b1 b2 => tests y n b (s1.trans b1) (b2.trans three)⟩ ?_
  · intro z n t t1 t2 on
    rcases eq_or_ne z x with rfl|ne
    · exact none t (s1.trans t1) (t2.trans five) on
    · exact empty z (abs_pos.mpr (sub_ne_zero.mpr ne)) n t (s1.trans t1) (t2.trans five) on
  · have := late.trans s1
    rw [← high_cast j.s.next] at this
    exact_mod_cast this

end
end Gacs.Paper.SteadyBirth
