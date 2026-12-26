module

public import Gacs.Paper.Uniform.LivePermit

/-! G → §19.5. Route all three systematic information bits and
both latch bits into the five pins used by the instruction tape.
Derive the order and orientation from the actual calendar. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Template Access
open scoped Classical
noncomputable section

open Seventeen Desk Desk.Wave
open scoped Template.Eval

structure Wired (x y : Thread) : Prop where
  left : y 16 = x 4
  center : y 18 = x 2
  right : y 20 = x 6
  negative : y 133 = x 131
  positive : y 134 = x 132

theorem Wired.next {x y z : Thread} (a : Wired x y) (b : runs id y z) : Wired x z :=
  ⟨(b 16 (by unfold needed watch; omega)).trans a.left,
   (b 18 (by unfold needed watch; omega)).trans a.center,
   (b 20 (by unfold needed watch; omega)).trans a.right,
   (b 133 (by unfold needed watch; omega)).trans a.negative,
   (b 134 (by unfold needed watch; omega)).trans a.positive⟩

theorem stageSame {n : ℕ} (c : n < 5) : repeats (stage n) := by
  interval_cases n
  · exact copying (a := 2) (b := 18) (.inl (by unfold needed watch; omega))
  · exact copying (a := 4) (b := 16) (.inl (by unfold needed watch; omega))
  · exact copying (a := 131) (b := 133) (.inr ⟨false,rfl⟩)
  · exact copying (a := 6) (b := 20) (.inl (by unfold needed watch; omega))
  exact copying (a := 132) (b := 134) (.inr ⟨true,rfl⟩)

variable {v : Visit} {x : ℕ → Thread}

def placed (v : Visit) (x : ℕ → Thread) (r : Fin 3) (n : ℕ) :=
  preparing v x r (pre v r.val + n*v.code)

namespace Flow
variable (z : Flow v x) {r : Fin 3}
include z
theorem shift (h : r.val < 2) {n : ℕ} (c : n < 5) :
    runs (stage n) (placed v x r n) (placed v x r (n+1)) := by
  have pay : 6*v.legalPeriod+5*v.code+6*v.s.Q ≤ Eval.unit v.s := (v.phase z.paid).1
  have point : pre v r.val ≤ 6*v.legalPeriod := by unfold pre; split <;> omega
  have q := (costs v).2.1
  have lim := Nat.mul_le_mul_right v.code (show n+1 ≤ 5 from c)
  rw [Nat.succ_mul] at lim
  unfold placed
  rw [Nat.succ_mul]
  apply z.runUp h (by omega) (by omega) _ (stageSame c)
  intro a l b
  rw [setup,ite_eq_right (by omega)]
  have k : (a-pre v r.val)/v.code = n := by
    apply Nat.le_antisymm
    · apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul q,Nat.succ_mul]; omega
    rw [Nat.le_div_iff_mul_le q]; omega
  rw [k]

theorem side (h : r.val < 2) {n : ℕ} (c : n < 5) :
    pins (shifted v x v.s.compute) (placed v x r n) := by
  apply z.stable
  · unfold day date
    have g : v.s.compute ≤ Wave.origin v.s r := Nat.le_add_right _ _
    omega
  have g := z.room h
  have y := sides _ _ z.located
  have w := Nat.mul_le_mul_right v.code c.le
  have u : 6*v.legalPeriod+5*v.code+6*v.s.Q ≤ Eval.unit v.s := (v.phase z.paid).1
  have point : pre v r.val ≤ 6*v.legalPeriod := by unfold pre; split <;> omega
  have d : 4*Eval.unit v.s ≤ Eval.span v.s := by unfold Eval.unit; omega
  have l := (stages v.s).1
  unfold day date
  omega

theorem argument (h : r.val < 2) (a : kept (shifted v x v.s.compute) (placed v x r 0)) :
    Wired (shifted v x v.s.compute) (placed v x r 5) ∧
    kept (shifted v x v.s.compute) (placed v x r 5) := by
  have i : runs (transfer 2 18) (placed v x r 0) (placed v x r 1) := z.shift h (n := 0) (by decide)
  have j : runs (transfer 4 16) (placed v x r 1) (placed v x r 2) := z.shift h (n := 1) (by decide)
  have k : runs (transfer 131 133) (placed v x r 2) (placed v x r 3) := z.shift h (n := 2) (by decide)
  have l : runs (transfer 6 20) (placed v x r 3) (placed v x r 4) := z.shift h (n := 3) (by decide)
  have m : runs (transfer 132 134) (placed v x r 4) (placed v x r 5) := z.shift h (n := 4) (by decide)
  have b := a.trans (i.unchanged (by decide))
  have c := (b.trans (j.unchanged (by decide))).trans (k.unchanged (by decide))
  have dn : placed v x r 2 131 = shifted v x v.s.compute 131 :=
    (z.side h (n := 2) (by decide) false).symm
  have up : placed v x r 4 132 = shifted v x v.s.compute 132 :=
    (z.side h (n := 4) (by decide) true).symm
  refine ⟨?_,(c.trans (l.unchanged (by decide))).trans (m.unchanged (by decide))⟩
  have ok (n : ℕ) (g : 16 ≤ n ∧ n ≤ 42 ∨ 133 ≤ n ∧ n ≤ 134) : needed n := by
    unfold needed watch; omega
  constructor
  · have v₀ := ok 16 (by decide)
    simpa [m _ v₀,l _ v₀,k _ v₀,j _ v₀,transfer] using b 2 (by decide) (by decide)
  · have v₀ := ok 18 (by decide)
    simpa [m _ v₀,l _ v₀,k _ v₀,j _ v₀,i _ v₀,transfer] using a 1 (by decide) (by decide)
  · have v₀ := ok 20 (by decide)
    simpa [m _ v₀,l _ v₀,transfer] using c 3 (by decide) (by decide)
  · have v₀ := ok 133 (by decide)
    simpa [m _ v₀,l _ v₀,k _ v₀,transfer] using dn
  · have v₀ := ok 134 (by decide)
    simpa [m _ v₀,transfer] using up

end Flow

end
end Gacs.Paper.Uniform.Live.Systematic
