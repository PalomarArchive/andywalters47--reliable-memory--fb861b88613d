module

public import Gacs.Paper.Uniform.LiveParityFlood

/-! §19.1. One coefficient pair contributes exactly the
bit prescribed by the actual binary-field multiplier. Terms
outside its one- or two-coordinate support reduce to zero. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}


variable {x : Trace} {a b : ℕ}

theorem untouched (w a b z i : ℕ) (e : k < acc ∨ sum < k) :
    (pair w a b z i).action k = .keep := by
  unfold pair
  unfold acc sum at e
  split_ifs <;> (apply other; simp only [tmpL,tmpR,sum,term,acc];omega)

theorem left_part (p : Plays w x t (ticks w) (pair w a b)) :
    Plays w x t w (flood left tmpL a) := by
  intro z h i b k h'
  have q := p z (by unfold ticks;omega) i b k h'
  rwa [pair,ite_eq_left h] at q

theorem right_part (p : Plays w x t (ticks w) (pair w a b)) :
    Plays w x (t+w) w (flood right tmpR b) := by
  apply p.block (by unfold ticks;omega)
  intro z l
  funext i
  rw [pair,ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]

theorem available (p : Plays w x t (ticks w) (pair w a b))
    (l : a < w) (r : b < w) (e : i < w) :
    x (t+2*w) i tmpL = x t a left ∧
    x (t+2*w) i tmpR = x t b right ∧
    x (t+2*w) i acc = x t i acc := by
  have L := left_part p
  have R := right_part p
  have old (dst : ℕ) (k : dst < Slot.boxes) (u : dst ≠ tmpL) (m : dst ≠ tmpR) :
      x (t+w+w) i dst = x t i dst :=
    (R.unchanged k e (fun _ _ => other _ m)).trans (L.unchanged k e (fun _ _ => other _ u))
  rw [show t+2*w = t+w+w by omega]
  refine ⟨(R.unchanged (by decide) e (fun _ _ => other _ (by decide))).trans
    (delivered l (by decide) L e),?_,old acc (by decide) (by decide) (by decide)⟩
  exact (delivered r (by decide) R e).trans
    (L.unchanged (by decide) r (fun _ _ => other _ (by decide)))

theorem support (d k : ℕ) (i : Fin (RS.width d)) :
    atBit (RS.width d) k i = Wire.reduce d k i := by
  have half : RS.width d / 2 = 3^d := Nat.mul_div_cancel_left _ (by decide : 0 < 2)
  rw [atBit,Wire.reduce,half]
  by_cases h : k%(3*3^d) < RS.width d
  · rw [ite_eq_left h,ite_eq_left (show k%(3*3^d) < 2*3^d from h)];rfl
  rw [ite_eq_right h,ite_eq_right (show ¬k%(3*3^d) < 2*3^d from h)]
  rfl

theorem masked (x : Plane) (i w a b : ℕ) :
    actBit (source x i) (x i term) (mask w a b i) =
      ((x i tmpL && x i tmpR) && atBit w (a+b) i) := by
  unfold mask
  cases atBit w (a+b) i <;> simp [actBit,source]


end
end Gacs.Paper.Uniform.Live.Parity

