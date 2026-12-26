module

public import Finish.Shift
public import Gacs.Paper.S17.Guard

/-! CLAUDE_1, 23 December 2026. §17.2. Heights read in the present window. A reading differs from the stored age by
the origin of the window, so every statement about differences of heights carries over. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
open Eleven Twelve Thirteen Fourteen Fifteen Frontier
set_option linter.concreteInstances false

variable {s : Level} [z : Shift] {x y : Cell s} {a b : ℤ} {j k : Bool}

/-- `a` is a lift of the reading of `x` in the present window. -/
def representsOn (x : Cell s) (a : ℤ) := (a : ZMod s.U) = x.age.on

theorem representsOn.back (h : representsOn x a) : represents x (a-z.back) := by
  unfold representsOn at h
  unfold represents
  rw [Int.cast_sub,h,on_mod,ZMod.natCast_mod,Nat.cast_add,Int.cast_natCast,add_sub_cancel_right]

theorem represents_on (x : Cell s) : representsOn x x.age.on := by simp [representsOn]

theorem jump_liftOn (p : representsOn x a) (q : representsOn y b)
    (m : -(s.U:ℤ) < 2*(b-a)) (n : 2*(b-a) ≤ s.U) :
    jump k x y = potential k y b - potential k x a := by
  rw [jump_lift p.back q.back (by omega) (by omega)]
  cases k <;> simp only [potential,signed,height,ite_true,Bool.false_eq_true,ite_false] <;> ring

theorem delta_liftOn (p : representsOn x a) (q : representsOn y b)
    (m : -(s.U:ℤ) < 2*(b-a)) (n : 2*(b-a) ≤ s.U) :
    offset x.age y.age = b-a := by
  rw [delta_lift p.back q.back (by omega) (by omega)]
  ring

theorem joined_heightOn (h : Matched x y j) (p : representsOn x a) (q : representsOn y b)
    (m : -(s.U:ℤ) < 2*(b-a)) (n : 2*(b-a) ≤ s.U) (k : siblings x y j) :
    height x a = height y b + 1 ∨ height y b = height x a + 1 := by
  have := joined_height h p.back q.back (by omega) (by omega) k
  unfold height at *
  omega

theorem adjacentOn (h : Matched x y j) (p : representsOn x a) (q : representsOn y b)
    (e : height x a = height y b + 1 ∨ height y b = height x a + 1) :
    siblings x y j :=
  adjacent h p.back q.back (by unfold height at *; omega)

theorem advancesOn (p : representsOn x a) (q : y.age = adjust x.age (sign k)) :
    representsOn y (a + sign k) := by
  have h := advances p.back q
  unfold represents at h
  unfold representsOn
  rw [on_mod,ZMod.natCast_mod,Nat.cast_add,←h]
  push_cast
  ring

end Gacs.Paper.Seventeen
